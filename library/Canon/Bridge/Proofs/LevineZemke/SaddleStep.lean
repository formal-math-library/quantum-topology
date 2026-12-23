/-
A saddle is pruned.
-/
import Canon.Bridge.Proofs.Knot.Movie.SaddleEuler
import Canon.Bridge.Proofs.LevineZemke.Labelling
import Canon.Bridge.Proofs.LevineZemke.SaddlePlaces
import Canon.Bridge.Proofs.LevineZemke.SaddleValue
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# A saddle is pruned

Up to an isotopy a saddle is a relabelling, a saddle of codes and a relabelling, and its reverse
is one whose band undoes the first.  So the two maps intertwine the dots and multiply to the sum
of the signed dots at the ends of the band, and the surface is labelled by one edge between the
components there.

## Main results

* `Canon.LinkHomology.IsReversedBand.comp_dressedChains`: a dressed saddle and back;
* `Canon.LinkHomology.mul_eq_windingSign`: the product of the two scalars;
* `Knot.IsSaddleStep.isPruned`.
-/

noncomputable section

open CategoryTheory Set Diagram
open scoped Manifold ContDiff

attribute [local instance] Mat_.linear

namespace Canon.LinkHomology

open Canon.BarNatan (colourWeight)

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} {C C' : LinkDiagram} {b : C.SaddleBand}
  {b' : C'.SaddleBand} {pre : D.Relabelling C} {post : (C.saddle b).Relabelling D'}
  {pre' : D'.Relabelling C'} {post' : (C'.saddle b').Relabelling D}

/-- A dressed saddle followed by one whose band undoes it is the sum of the dots at the ends. -/
theorem IsReversedBand.comp_dressedChains
    (h : IsReversedBand b b' (LinkDiagram.Relabelling.between pre' post.inverse)
      (LinkDiagram.Relabelling.between pre post'.inverse))
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar)
    (hC' : (VirtualTangleDiagram.ofLinkDiagram C').IsPlanar)
    (hS' : (VirtualTangleDiagram.ofLinkDiagram (C'.saddle b')).IsPlanar) :
    (relabelChains R post' ∘ₗ saddleChains R 0 0 b' ∘ₗ relabelChains R pre') ∘ₗ
        relabelChains R post ∘ₗ saddleChains R 0 0 b ∘ₗ relabelChains R pre =
      pointDot R D (pre.inverse.point b.ends.1) + pointDot R D (pre.inverse.point b.ends.2) := by
  have hN : relabelChains R pre ∘ₗ relabelChains R post' =
      relabelChains R (LinkDiagram.Relabelling.between pre post'.inverse) :=
    relabelChains_comp_of_isPlanar (fun _ => rfl) (fun _ => rfl) hS' hD hC
  have hM : relabelChains R pre' ∘ₗ relabelChains R post =
      relabelChains R (LinkDiagram.Relabelling.between pre' post.inverse) :=
    relabelChains_comp_of_isPlanar (fun _ => rfl) (fun _ => rfl) hS hD' hC'
  have hround := h.comp_saddleChains (R := R) hC hS hC' hS'
  refine LinearMap.ext fun v => ?_
  refine Function.LeftInverse.injective (g := relabelChains R pre.inverse)
    (LinearMap.congr_fun (relabelChains_inverse_comp pre hD hC)) ?_
  have e₁ := LinearMap.congr_fun hround (relabelChains R pre v)
  have e₂ := LinearMap.congr_fun
    (relabelChains_comp_pointDot (R := R) pre hD hC (pre.inverse.point b.ends.1)) v
  have e₃ := LinearMap.congr_fun
    (relabelChains_comp_pointDot (R := R) pre hD hC (pre.inverse.point b.ends.2)) v
  rw [pre.point_point_inverse] at e₂ e₃
  rw [← hN, ← hM] at e₁
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at e₁ e₂ e₃ ⊢
  exact e₁.trans (congrArg₂ (· + ·) e₂ e₃).symm

/-- Scalars that undo the signs of two reorderings, one undoing the other, and twice the weight of
degree `-1` of a colour multiply to the sign of the colour. -/
theorem mul_eq_windingSign {m n : ℕ} {f : Fin m → Fin n} {g : Fin n → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : g ∘ f = id)
    (B : Finset (Fin m)) (β : Bool) {x x' : GaussianInt}
    (hx : x * ((-1) ^ inversionsOn f B * colourWeight β (-1)) = 1)
    (hx' : x' * ((-1) ^ inversionsOn g (B.image f) * colourWeight β (-1)) = 1) :
    x * x' = windingSign β := by
  have hsigns : (-1 : GaussianInt) ^ inversionsOn f B * (-1) ^ inversionsOn g (B.image f) = 1 := by
    have he := even_inversionsOn_comp hf hg B
    rw [h, inversionsOn_of_strictMono strictMono_id, Nat.add_zero] at he
    rw [← pow_add]
    exact he.neg_one_pow
  have hw : colourWeight β (-1) * colourWeight β (-1) * windingSign β = 1 := by
    rw [← colourWeight_two, ← BarNatan.colourWeight_add, ← BarNatan.colourWeight_add,
      show (-1 : ℤ) + -1 + 2 = 0 from rfl, colourWeight_zero]
  set w := colourWeight β (-1)
  have huw : x * x' * (w * w) = 1 := by
    calc x * x' * (w * w) = x * x' * (w * w) * ((-1) ^ inversionsOn f B *
          (-1) ^ inversionsOn g (B.image f)) := by rw [hsigns, mul_one]
      _ = (x * ((-1) ^ inversionsOn f B * w)) * (x' * ((-1) ^ inversionsOn g (B.image f) * w)) := by
        ring
      _ = 1 := by rw [hx, hx', mul_one]
  calc x * x' = x * x' * (w * w * windingSign β) := by rw [hw, mul_one]
    _ = windingSign β := by rw [← mul_assoc, huw, one_mul]

/-- A map of a dressed saddle takes the variable of a place to that of the place to which the dot
there goes, if the colour is kept. -/
theorem eqOnHomology_componentAction_dressed {L L₁ : Link} {V : D.Drawing L}
    {V₁ : D'.Drawing L₁} {φ : Chains R D →ₗ[R] Chains R D'}
    (hφ : φ = relabelChains R post ∘ₗ saddleChains R 0 0 b ∘ₗ relabelChains R pre)
    (hd : khovanovDifferential R D' ∘ₗ φ = φ ∘ₗ khovanovDifferential R D)
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar)
    {p : MarkedPoint D.toUnorientedDiagram} {q : MarkedPoint (C.saddle b).toUnorientedDiagram}
    (hdot : saddleChains R 0 0 b ∘ₗ pointDot R C (pre.point p) =
      pointDot R (C.saddle b) q ∘ₗ saddleChains R 0 0 b)
    (hcol : windingColour ⟨L₁, D', V₁⟩ (post.point q) = windingColour ⟨L, D, V⟩ p) :
    EqOnHomology R
      (componentAction R ⟨L₁, D', V₁⟩
        (MvPolynomial.X (pointComponent ⟨L₁, D', V₁⟩ (post.point q))) ∘ₗ φ)
      (φ ∘ₗ componentAction R ⟨L, D, V⟩
        (MvPolynomial.X (pointComponent ⟨L, D, V⟩ p))) := by
  refine ((eqOnHomology_componentAction_X R ⟨L₁, D', V₁⟩ (post.point q)).comp_right hd).trans
    (EqOnHomology.trans (EqOnHomology.of_eq ?_)
      ((eqOnHomology_componentAction_X R ⟨L, D, V⟩ p).symm.comp_left hd))
  rw [signedDot, signedDot, hcol, LinearMap.smul_comp, LinearMap.comp_smul, hφ]
  congr 1
  refine LinearMap.ext fun v => ?_
  have e₁ := LinearMap.congr_fun
    (relabelChains_comp_pointDot (R := R) pre V.isPlanar_ofLinkDiagram hC p) v
  have e₂ := LinearMap.congr_fun hdot (relabelChains R pre v)
  have e₃ := LinearMap.congr_fun
    (relabelChains_comp_pointDot (R := R) post hS V₁.isPlanar_ofLinkDiagram q)
    (saddleChains R 0 0 b (relabelChains R pre v))
  simp only [LinearMap.comp_apply] at e₁ e₂ e₃ ⊢
  exact ((congrArg _ (congrArg _ e₁)).trans ((congrArg _ e₂).trans e₃)).symm

end Canon.LinkHomology

namespace Knot

open Canon Canon.BarNatan Canon.ClarkMorrisonWalker Canon.LinkHomology

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The polynomial pulled back along one edge without births. -/
theorem pullback_edge {ι ι' : Type*} (a b : ι) (r : ι' → ι) (q : MvPolynomial ι' ℤ) :
    SaddleGraph.pullback
        (⟨Empty, inferInstance, {(.inl a, .inl b)}, fun j => .inl (r j)⟩ : SaddleGraph ι ι') q =
      (MvPolynomial.X a + MvPolynomial.X b) * MvPolynomial.rename r q := by
  have he := SaddleGraph.bornCoeff_rename_mul (β := Empty)
    ((MvPolynomial.X a + MvPolynomial.X b) * MvPolynomial.rename r q) 1
  rw [MvPolynomial.coeff_one, if_pos (Subsingleton.elim _ _), map_one, map_one, mul_one,
    mul_one] at he
  refine Eq.trans ?_ he
  simp [SaddleGraph.pullback, SaddleGraph.poly, MvPolynomial.rename_rename, Function.comp_def]

/-- Maps that intertwine the variables along `r` and compose to the signed dots at two points pull
back along the edge between their components. -/
theorem eqOnHomology_pullback_edge {Z W : Canon.DrawnDiagram}
    {ψ : Chains GaussianInt Z.diagram →ₗ[GaussianInt] Chains GaussianInt W.diagram}
    {ψ' : Chains GaussianInt W.diagram →ₗ[GaussianInt] Chains GaussianInt Z.diagram}
    (hd' : khovanovDifferential GaussianInt Z.diagram ∘ₗ ψ' =
      ψ' ∘ₗ khovanovDifferential GaussianInt W.diagram)
    (r : Fin W.link.numComponents → Fin Z.link.numComponents)
    (hr : ∀ j, EqOnHomology GaussianInt (componentAction GaussianInt W (MvPolynomial.X j) ∘ₗ ψ)
      (ψ ∘ₗ componentAction GaussianInt Z (MvPolynomial.X (r j))))
    {p₁ p₂ : MarkedPoint Z.diagram.toUnorientedDiagram} {u : GaussianInt}
    (hu : u = windingSign (windingColour Z p₁))
    (hp₂ : windingColour Z p₂ = windingColour Z p₁)
    (hψ : ψ' ∘ₗ ψ = pointDot GaussianInt Z.diagram p₁ + pointDot GaussianInt Z.diagram p₂)
    (q : MvPolynomial (Fin W.link.numComponents) ℤ) :
    EqOnHomology GaussianInt (u • (ψ' ∘ₗ componentAction GaussianInt W q ∘ₗ ψ))
      (componentAction GaussianInt Z
        ((MvPolynomial.X (pointComponent Z p₁) + MvPolynomial.X (pointComponent Z p₂)) *
          MvPolynomial.rename r q)) := by
  refine (((eqOnHomology_componentAction_rename r hr q).comp_left hd').smul u).trans ?_
  rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.smul_comp, hψ, hu,
    map_add]
  refine (EqOnHomology.trans (EqOnHomology.of_eq ?_)
    ((eqOnHomology_componentAction_X GaussianInt Z p₁).add
      (eqOnHomology_componentAction_X GaussianInt Z p₂)).symm).comp_right
        (khovanovDifferential_comp_componentAction GaussianInt Z _)
  rw [signedDot, signedDot, hp₂, smul_add, windingSign, Int.cast_smul_eq_zsmul,
    Int.cast_smul_eq_zsmul]

variable {κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
  (hκ : ∀ Z : Canon.DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
    (κ Z).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
      (windingCycle Z).colour)

include hκ in
/-- **A saddle is pruned.** -/
theorem IsSaddleStep.isPruned (hk : s.kind = .saddle) (h : IsSaddleStep F G E s) :
    IsPruned κ F G E := by
  obtain ⟨A, T, a₀, c₀, C, b, L, L', V, V', pre, post,
    ⟨hT, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃⟩, hund, hA, hag, hFG, hoff, hF, hG, hout⟩ :=
    h.exists_movie_places hk
  obtain ⟨T', a₁, c₁, C', b', M, M', U, U', pre', post', hT', ha', hac', hc', hM, hM',
    hu₁, hu₂, hu₃, hund'⟩ := h.reverse.exists_underlies (by rw [s.kind_reverse, hk]; rfl)
  obtain ⟨φ, x, hv, hφ, hx, hOG, hcol⟩ :=
    exists_value_of_saddle_movie hκ hT ha hac hc hL hL' hw₁ hw₂ hw₃
  obtain ⟨φ', x', hv', hφ', hx', -, -⟩ :=
    exists_value_of_saddle_movie hκ hT' ha' hac' hc' hM hM' hu₁ hu₂ hu₃
  have hrev := DressedStep.isReversedBand hund hund' (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  have hV₀ := V.isPlanar_ofLinkDiagram
  have hV₁ := V'.isPlanar_ofLinkDiagram
  have hend₁ : b.IsEndPlace (pre.point (pre.inverse.point b.ends.1)) := by
    rw [pre.point_point_inverse]; exact (b.isEndPlace_iff _).2 (.inl (.inl rfl))
  have hend₂ : b.IsEndPlace (pre.point (pre.inverse.point b.ends.2)) := by
    rw [pre.point_point_inverse]; exact (b.isEndPlace_iff _).2 (.inr (.inl rfl))
  have hd := khovanovDifferential_comp_formalChains φ
  -- the colours of the places away from the band
  have hkeep : ∀ p, windingColour G.drawnDiagram (post.point (b.point (pre.point p))) =
      windingColour F.drawnDiagram p := fun p => by
    have k₁ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₁ ha
      (Icc_subset_Icc le_rfl (hac.trans hc).le) T.slice_zero hL
    have k₂ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₂ hac
      (Icc_subset_Icc ha.le hc.le) hL hL'
    have k₃ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₃ hc
      (Icc_subset_Icc (ha.trans hac).le le_rfl) hL' T.slice_one
    exact (k₃ _).trans ((k₂ _ _ (.inl rfl)).trans (k₁ p))
  -- each component after the saddle and its vertex
  have hvertex : ∀ j : Fin G.n, ∃ i : Fin F.n,
      (∃ θ, (((G.link j θ) 0, (G.link j θ) 1) ∈ A ∧
          i = pointComponent F.drawnDiagram (pre.inverse.point b.ends.1)) ∨
        G.link j θ ∈ range (F.link i)) ∧
      EqOnHomology GaussianInt
        (componentAction GaussianInt G.drawnDiagram (MvPolynomial.X j) ∘ₗ
          formalChains GaussianInt φ)
        (formalChains GaussianInt φ ∘ₗ
          componentAction GaussianInt F.drawnDiagram (MvPolynomial.X i)) := fun j => by
    obtain ⟨r, rfl⟩ := pointComponent_surjective G.drawnDiagram j
    obtain ⟨q, rfl⟩ := post.exists_point_eq r
    by_cases hq : b.IsSidePlace q
    · refine ⟨_, ?_, eqOnHomology_componentAction_dressed (V := F.toDrawing) (V₁ := G.toDrawing)
        hφ hd hV₀ hV₁ (saddleChains_comp_pointDot_of_isEndPlace b (isPlanar_of_ofLinkDiagram hV₀)
          (isPlanar_of_ofLinkDiagram hV₁) hend₁ hq) (hcol _ q hend₁ hq).1⟩
      obtain ⟨⟨j, t⟩, hlies, ht⟩ := (hG q).2 hq
      obtain rfl : j = _ := LinkDiagram.Drawing.LiesOn.fst_eq_pointComponent hlies
      exact ⟨2 * Real.pi * t, .inl ⟨ht, rfl⟩⟩
    · obtain ⟨p, rfl, θ, hθ⟩ := h.exists_meet hund hag hFG hoff hF hq
      exact ⟨_, ⟨θ, .inr hθ⟩, eqOnHomology_componentAction_dressed (V := F.toDrawing)
        (V₁ := G.toDrawing) hφ hd hV₀ hV₁ (saddleChains_comp_pointDot b
          (isPlanar_of_ofLinkDiagram hV₀) (isPlanar_of_ofLinkDiagram hV₁) (.inl (pre.point p)))
        (hkeep p)⟩
  choose r hr hrX using hvertex
  refine ⟨⟨Empty, inferInstance,
    {(.inl (pointComponent F.drawnDiagram (pre.inverse.point b.ends.1)),
      .inl (pointComponent F.drawnDiagram (pre.inverse.point b.ends.2)))},
    fun j => .inl (r j)⟩, ?_, ?_, ?_⟩
  · refine E.isLabelledBy_of_window (W := {y | (y 0, y 1) ∈ A})
      (hA.preimage (by fun_prop))
      (.inl (pointComponent F.drawnDiagram (pre.inverse.point b.ends.1)))
      hout (fun i θ hi => ?_) (fun b' => b'.elim) fun j => ?_
    · have hsh : F.link.toPeriodOne.shadow i (θ / (2 * Real.pi)) ∈ A := by
        show ((F.link i (2 * Real.pi * (θ / (2 * Real.pi)))) 0,
          (F.link i (2 * Real.pi * (θ / (2 * Real.pi)))) 1) ∈ A
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
        exact hi
      rcases F.toDrawing.eq_or_eq_of_shadow_mem hoff hF hsh with rfl | rfl
      exacts [rfl, (Quot.sound (Multiset.mem_singleton_self _)).symm]
    · obtain ⟨θ, ⟨hθ, hi⟩ | hθ⟩ := hr j
      exacts [⟨θ, .inl ⟨hθ, congrArg _ (congrArg Sum.inl hi)⟩⟩, ⟨θ, .inr ⟨r j, hθ, rfl⟩⟩]
  · rw [h.eulerCharacteristic_eq]
    simp [SaddleGraph.euler]
  refine ⟨φ, φ', x, x', hv, hv', fun q => ?_⟩
  -- the band back has the colour of the band
  have hscalar : x * x' = windingSign (windingColour F.drawnDiagram
      (pre.inverse.point b.ends.1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (LinkDiagram.Relabelling.between pre' post.inverse).point q =
        b'.ends.1 := LinkDiagram.Relabelling.point_surjective _ _
    have hside : b.IsSidePlace q := (hrev.isEndPlace_iff q).1 (by
      rw [hq]; exact (b'.isEndPlace_iff _).2 (.inl (.inl rfl)))
    have hpoint : pre'.inverse.point b'.ends.1 = post.point q := by
      rw [← hq, show (LinkDiagram.Relabelling.between pre' post.inverse).point q =
        pre'.point (post.point q) from by rcases q with y | l <;> rfl, pre'.point_inverse_point]
    rw [hpoint, (hcol _ q hend₁ hside).1, hOG] at hx'
    exact mul_eq_windingSign (post.crossing.injective.comp pre.crossing.injective)
      (post'.crossing.injective.comp pre'.crossing.injective)
      (funext fun i => pre.crossing.injective (hrev.crossing_eq (pre.crossing i))) _ _ hx hx'
  refine EqOnHomology.trans (eqOnHomology_pullback_edge (khovanovDifferential_comp_formalChains φ')
    r hrX hscalar (hcol _ _ hend₂ ((b.isSidePlace_iff b.newEnds.1).2 (.inl (.inl rfl)))).2 ?_ q)
    (EqOnHomology.of_eq (congrArg _ (pullback_edge _ _ r q).symm))
  rw [hφ, hφ']
  exact hrev.comp_dressedChains F.toDrawing.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram hV₀ hV₁ U.isPlanar_ofLinkDiagram U'.isPlanar_ofLinkDiagram

end Knot

end
