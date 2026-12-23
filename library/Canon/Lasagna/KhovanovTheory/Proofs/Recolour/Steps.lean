/-
Shown steps are blind to reversed components.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour.Flipped
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour.Static
import Canon.Lemmas.BarNatan.Flip.Realized
import Canon.Lemmas.BarNatan.Flip.Step

/-!
# Shown steps are flip blind

A cobordism with the points of one that shows a step, between links with components reversed, is
cut into planar isotopies and the elementary cobordism with the same points.  Its colours agree at
everything that the step relates, so it shows the flipped step, which has the same entries.

## Main results

* `Lasagna.DrawnRecord.isFlipBlind_of_isShownBy`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
  {a : Fin F.n → Bool} {b : Fin G.n → Bool}
  {E' : LinkCobordism (F.link.reorient a) (G.link.reorient b)}

/-- Along a trace every component keeps its colour. -/
theorem IsTrace.colour_eq
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (hT : IsTrace F G E Φ e) (h : E'.carrier = E.carrier)
    (i : Fin F.n) : a i = b (e i) := by
  refine LinkCobordism.eq_of_isPreconnected_bottom_top E h
    (C := (fun t => (Φ t i 0, t)) '' Set.Icc (0 : ℝ) 1)
    (isPreconnected_Icc.image _ (Continuous.continuousOn ?_)) ?_ (s := 0) (u := 0)
    ⟨0, Set.left_mem_Icc.2 zero_le_one, ?_⟩ ⟨1, Set.right_mem_Icc.2 zero_le_one, ?_⟩
  · exact ((hT.1 i).continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_id
  · rintro _ ⟨t, ht, rfl⟩
    exact (hT.2.2.2 t ht _).2 (Set.mem_iUnion.2 ⟨i, 0, rfl⟩)
  · exact Prod.ext (show Φ 0 i 0 = F.link i 0 by rw [hT.2.1]) rfl
  · exact Prod.ext (hT.2.2.1 i 0) rfl

/-- At an elementary cobordism the colours agree at all that the step relates. -/
theorem MovieStep.IsRealizedBy.colours (hE : s.IsRealizedBy F G E) (h : E'.carrier = E.carrier) :
    (∀ d d', s.dart d d' → a (F.comp d) = b (G.comp d')) ∧
      (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
      (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
      ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') := by
  have key : ∀ Φ e, IsTrace F G E Φ e → TracksFamily F G Φ e s →
      (∀ d d', s.dart d d' → a (F.comp d) = b (G.comp d')) ∧
        (∀ j j', s.loop j j' → a (F.loop j) = b (G.loop j')) ∧
        (∀ j d', s.loopDart j d' → a (F.loop j) = b (G.comp d')) ∧
        ∀ d j', s.dartLoop d j' → a (F.comp d) = b (G.loop j') := fun Φ e hT hs => by
    have hc := fun i => hT.colour_eq h i
    refine ⟨fun d d' hd => ?_, fun j j' hd => ?_, fun j d' hd => ?_, fun d j' hd => ?_⟩
    · rw [((hs.1 d d').1 hd).1]; exact hc _
    · rw [(hs.2.1 j j').1 hd]; exact hc _
    · rw [(hs.2.2.1 j d').1 hd]; exact hc _
    · rw [(hs.2.2.2 d j').1 hd]; exact hc _
  unfold MovieStep.IsRealizedBy at hE
  cases hk : s.kind <;> rw [hk] at hE <;> simp only at hE
  · obtain ⟨Φ, e, hT, -, hs⟩ := hE
    exact key Φ e hT hs
  · obtain ⟨Φ, e, D, c, r, t₀, hT, -, -, -, -, -, -, hs⟩ := hE
    exact key Φ e hT hs
  · exact IsBirthStep.colours_eq hE h
  · exact IsDeathStep.colours_eq hE h
  · exact IsSaddleStep.colours_eq hE h

end Knot

namespace Lasagna.DrawnRecord

variable {so : StateOrders} {X Y : DrawnRecord}

/-- The identification read with the shift under another name. -/
theorem flipIso_eq (X : DrawnRecord) (a : Fin X.frame.n → Bool) {k : ℤ} (e : X.flipShift a = k)
    (h : ((X.diagram.flip (X.flipOf a)).numNegative : ℤ) = X.diagram.numNegative + k)
    (r r' : ℤ) (hr : X.flipShift a + r = r') :
    X.flipIso a so r r' hr = OrientedTangleDiagram.flipHomologyIso (X.flipOf a) khFunctor
      (so (X.flipRecord a).diagram) (so X.diagram) h r r' (e ▸ hr) := by
  subst e
  rfl

/-- **Shown steps are flip blind.** -/
theorem isFlipBlind_of_isShownBy (σ : MovieStep X.diagram Y.diagram)
    (E : Knot.LinkCobordism X.link Y.link) (hE : σ.toKnot.IsShownBy X.frame Y.frame E) :
    IsFlipBlind so E := by
  intro a b U hU
  obtain ⟨F', G', I, E₀, I', hI, hE₀, hI', hiso⟩ := hE
  obtain ⟨U₁, hU₁, hiso₁⟩ :=
    Knot.LinkCobordism.exists_isotopicB_of_carrier (Knot.LinkCobordism.IsotopicB.symm hiso) U hU
  obtain ⟨d, V, J', hV, hJ', hiso₂⟩ :=
    Knot.LinkCobordism.exists_stack_of_carrier (I.stack E₀) I' U₁ hU₁
  obtain ⟨c, J, E₁, hJ, hE₁, hiso₃⟩ := Knot.LinkCobordism.exists_stack_of_carrier I E₀ V hV
  -- the same choice of components at the frames before and after the elementary cobordism
  have hfF : (∀ x, (X.flipOf a).point (Sum.inr ⟨x.1, x.2⟩) = c (F'.comp x)) ∧
      ∀ l, (X.flipOf a).loop l = c (F'.loop l).1 := by
    obtain ⟨Φ, e, hT, -, hd, hl, -, -⟩ := hI
    refine ⟨fun x => ?_, fun l => ?_⟩
    · rw [X.flipOf_point a, ((hd x x).1 rfl).1]
      exact hT.colour_eq hJ _
    · rw [X.flipOf_loop a, show (F'.loop l).1 = e (X.frame.loop l) from (hl l l).1 rfl]
      exact hT.colour_eq hJ _
  have hgG : (∀ y, (Y.flipOf b).point (Sum.inr ⟨y.1, y.2⟩) = d (G'.comp y)) ∧
      ∀ l, (Y.flipOf b).loop l = d (G'.loop l).1 := by
    obtain ⟨Φ, e, hT, -, hd, hl, -, -⟩ := hI'
    refine ⟨fun y => ?_, fun l => ?_⟩
    · rw [Y.flipOf_point b, ((hd y y).1 rfl).1]
      exact (hT.colour_eq hJ' _).symm
    · rw [Y.flipOf_loop b, show (Y.frame.loop l).1 = e (G'.loop l) from (hl l l).1 rfl]
      exact (hT.colour_eq hJ' _).symm
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hE₀.colours hE₁
  obtain ⟨σ', hent, hknot, hnum⟩ := σ.exists_flip (X.flipOf a) (Y.flipOf b)
    (fun x y h => ((hfF.1 x).trans (r₁ x y h)).trans (hgG.1 y).symm)
    (fun n n' h => ((hfF.2 n).trans (r₂ n n' h)).trans (hgG.2 n').symm)
    (fun n y h => ((hfF.2 n).trans (r₃ n y h)).trans (hgG.1 y).symm)
    (fun x n' h => ((hfF.1 x).trans (r₄ x n' h)).trans (hgG.2 n').symm)
    (fun hk => by
      unfold Knot.MovieStep.IsRealizedBy at hE₀
      rw [hk] at hE₀
      obtain ⟨κ, h₁, h₂⟩ := Knot.IsSaddleStep.exists_colour hE₀ hE₁
      exact ⟨κ, fun n hn hy => (hfF.2 n).trans (h₁ n hn hy),
        fun n' hn hx => (hgG.2 n').trans (h₂ n' hn hx)⟩)
  -- the flipped step is shown
  have hshown : σ'.toKnot.IsShownBy (X.flipRecord a).frame (Y.flipRecord b).frame
      ((J.stack E₁).stack J') := by
    rw [hknot]
    refine ⟨F'.flipFrame (X.flipOf a) c hfF.1, G'.flipFrame (Y.flipOf b) d hgG.1, J, E₁, J',
      Knot.IsPlanarIsotopy.flip (X.flipOf_point a) hfF.1 hI hJ
        (fun Φ e hT i => hT.colour_eq hJ i),
      Knot.MovieStep.IsRealizedBy.flip hfF.1 hgG.1 hE₀ hE₁
        (fun _ Φ e hT i => hT.colour_eq hE₁ i),
      Knot.IsPlanarIsotopy.flip hgG.1 (Y.flipOf_point b) hI' hJ'
        (fun Φ e hT i => hT.colour_eq hJ' i), ?_⟩
    exact Knot.LinkCobordism.IsotopicB.refl _
  have hk : X.flipShift a = Y.flipShift b := by
    simp only [flipShift, flipRecord]
    omega
  obtain ⟨ε₀, hε₀⟩ := exists_sign_khMap so
    (J := [])
    (m := @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _
      (@Quiver.Path.nil _ BarNatan.movieQuiver _) σ)
    ((Knot.Movie.represents_single _ _ _ _ E).2 ⟨rfl, ⟨F', G', I, E₀, I', hI, hE₀, hI', hiso⟩⟩)
    (Knot.LinkCobordism.IsotopicB.refl E)
  obtain ⟨ε₁, hε₁⟩ := exists_sign_khMap so
    (X := X.flipRecord a) (Y := Y.flipRecord b) (S := U) (S' := (J.stack E₁).stack J')
    (J := [])
    (m := @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _
      (@Quiver.Path.nil _ BarNatan.movieQuiver _) σ')
    ((Knot.Movie.represents_single σ'.toKnot (X.flipRecord a).frame [] (Y.flipRecord b).frame
      ((J.stack E₁).stack J')).2 ⟨rfl, hshown⟩)
    (((hiso₃.stack_left J').symm.comp hiso₂.symm).comp hiso₁)
  refine ⟨hk, ε₁ * ε₀, fun r r' hX hY => ?_⟩
  have h₁' : khMap so (X.flipRecord a) (Y.flipRecord b) U r =
      (ε₁ : ℤ) • (homology khFunctor r).map ((KomH.quotient _).map
        (σ'.map (so (X.flipRecord a).diagram) (so (Y.flipRecord b).diagram))) := by
    refine (hε₁ r).trans ?_
    simp only [Movie.homologyMap, Movie.map, Category.id_comp]
    rfl
  have h₀' : khMap so X Y E r' =
      (ε₀ : ℤ) • (homology khFunctor r').map ((KomH.quotient _).map
        (σ.map (so X.diagram) (so Y.diagram))) := by
    refine (hε₀ r').trans ?_
    simp only [Movie.homologyMap, Movie.map, Category.id_comp]
    rfl
  have hnat := OrientedTangleDiagram.homology_map_flip_comp (X.flipOf a) khFunctor (Y.flipOf b)
    (so (X.flipRecord a).diagram) (so X.diagram) (so (Y.flipRecord b).diagram) (so Y.diagram)
    (k := X.flipShift a) (add_sub_cancel _ _).symm (by rw [hk]; exact (add_sub_cancel _ _).symm)
    (ε := 1) (fun s t => (hent s t).trans (one_smul ℤ _).symm)
    (MovieStep.isChainMap_entry σ) (MovieStep.isChainMap_entry σ') r r' hX
  rw [one_smul] at hnat
  have key : ∀ {P Q R S : ModuleCat ℤ} (f' : P ⟶ R) (f : Q ⟶ S) (T₁ : P ⟶ Q) (T₂ : R ⟶ S)
      (u v : ℤˣ), f' ≫ T₂ = T₁ ≫ f →
        ((u : ℤ) • f') ≫ T₂ = ((u * v : ℤˣ) : ℤ) • (T₁ ≫ ((v : ℤ) • f)) := by
    intro P Q R S f' f T₁ T₂ u v h
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, mul_assoc,
      Int.units_mul_self, mul_one, h]
  have hYn : ((Y.diagram.flip (Y.flipOf b)).numNegative : ℤ) =
      Y.diagram.numNegative + X.flipShift a := by
    rw [hk]; exact (add_sub_cancel _ _).symm
  rw [h₁', h₀', flipIso_eq Y b hk.symm hYn r r' hY]
  exact key _ _ _ _ ε₁ ε₀ hnat

end Lasagna.DrawnRecord

end
