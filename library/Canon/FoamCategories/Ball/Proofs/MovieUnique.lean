/-
Movies of one cobordism have one map, given a column theory of foam complexes.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FurtherNotions.CobordismSign
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Assembly

/-!
# Uniqueness of maps of movies from a column theory

Let a column theory with values in foam complexes up to homotopy be given, with an isomorphism of
its object at the diagram of each drawn link with the complex of that link's own diagram.  If it
is lawful, has values by small columns that columns absorb and that windows keep, and if each
event is isotopic to a surface that, run during any interval of time, has a stable value whose map
on homology is the map of the event with the sign of its cobordism, then all movies presenting a
cobordism have one map: a movie is, up to isotopy, one surface on which the events follow each
other, isotopic surfaces are joined by fine ones, and they have one sign.

## Main definitions

* `FloerLinks.MovieUnique.placed`: a drawn diagram of the other part of the library on a drawn link.
* `FloerLinks.MovieUnique.readMap`: the map on homology of a morphism between such objects.
* `FloerLinks.MovieUnique.HasStableMap`: the map is, up to isotopy, a stable value.
* `FloerLinks.MovieUnique.HasEventValues`: the events have their maps, with the signs of their
  cobordisms, as stable values.

## Main results

* `FloerLinks.MovieUnique.movieMap_eq`: maps of movies of isotopic cobordisms are equal.
-/

noncomputable section

open CategoryTheory FoamCat Knot Set
open FurtherNotions.CobordismSign (sign sign_congr sign_mul_self sign_stack smul_comp_smul)
open scoped Manifold ContDiff

namespace FloerLinks.MovieUnique

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The link of a drawn link, read with period one, has a drawing. -/
theorem exists_drawing (X : DrawnLink) :
    ∃ D : Canon.LinkDiagram, Nonempty (D.Drawing X.link.toPeriodOne) := by
  obtain ⟨-, ⟨P, hP⟩, -⟩ := X.draws
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents P
  let F : Frame ⟨Q, o⟩ := ⟨_, X.link, P, hP, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  exact ⟨_, ⟨F.toDrawing⟩⟩

/-- A drawn diagram of the other part of the library on the link of a drawn link. -/
def placed (X : DrawnLink) : Canon.DrawnDiagram :=
  ⟨X.link.toPeriodOne, (exists_drawing X).choose, (exists_drawing X).choose_spec.some⟩

variable {N : ℕ} (k : Type) [CommRing k] (Θ : Canon.LinkCobordism.ColumnTheory (FoamKom N))
  (read : ∀ X : DrawnLink, Θ.obj (placed X) ≅ (⟨X.diagram⟩ : FoamKom N))

/-- The map on homology of a morphism between the objects at two drawn links. -/
def readMap {X Y : DrawnLink} (φ : Θ.obj (placed X) ⟶ Θ.obj (placed Y)) :
    KhR N k X.diagram →ₗ[k] KhR N k Y.diagram :=
  FoamKom.homologyMap k (X := ⟨X.diagram⟩) (Y := ⟨Y.diagram⟩) ((read X).inv ≫ φ ≫ (read Y).hom)

/-- The map of a composite is the composite of the maps. -/
theorem readMap_comp {X Y Z : DrawnLink} (φ : Θ.obj (placed X) ⟶ Θ.obj (placed Y))
    (ψ : Θ.obj (placed Y) ⟶ Θ.obj (placed Z)) :
    readMap k Θ read (φ ≫ ψ) = (readMap k Θ read ψ).comp (readMap k Θ read φ) := by
  simp only [readMap]
  rw [← FoamKom.homologyMap_comp]
  simp

/-- The cobordism is isotopic to one that has, during every interval of time, a stable value
whose map on homology is the given one. -/
def HasStableMap {X Y : DrawnLink} (S : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) : Prop :=
  ∃ (S₀ : LinkCobordism X.link Y.link) (φ : Θ.obj (placed X) ⟶ Θ.obj (placed Y)),
    S.IsotopicB S₀ ∧ readMap k Θ read φ = f ∧
    ∀ {L₀ L₁ : Canon.Link} (T : Canon.LinkCobordism L₀ L₁) (a b : ℝ), a < b →
      Icc a b ⊆ Icc 0 1 → S₀.toSlab.IsPart T a b →
      Θ.IsStableValue T a (placed X) b (placed Y) φ

/-- Each event has, up to isotopy, its map with the sign of its cobordism as stable value. -/
def HasEventValues : Prop :=
  ∀ (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
    IsPlanarEvent N k X Y E f ∨ IsMoveEvent N k X Y E f ∨ IsFlatEvent N k X Y E f →
    HasStableMap k Θ read E (sign E • f)

variable {k Θ read}

/-- The lower half of a stack is the part of it until one half. -/
theorem isPart_stack_left {n₀ n₁ n₂ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    S.toSlab.IsPart (S.stack S').toSlab 0 (1 / 2) := fun p u v hp => by
  rw [LinkCobordism.isPositiveFrame_stack_left S S'
    (p := (p.1, 0 + p.2 * (1 / 2 - 0))) ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  ring_nf

/-- The upper half of a stack is the part of it from one half on. -/
theorem isPart_stack_right {n₀ n₁ n₂ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    S'.toSlab.IsPart (S.stack S').toSlab (1 / 2) 1 := fun p u v hp => by
  rw [LinkCobordism.isPositiveFrame_stack_right S S'
    (p := (p.1, 1 / 2 + p.2 * (1 - 1 / 2))) ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  ring_nf

/-- Composites of such cobordisms are of this kind. -/
theorem HasStableMap.comp {X Y Z : DrawnLink} {S₁ : LinkCobordism X.link Y.link}
    {S₂ : LinkCobordism Y.link Z.link} {S : LinkCobordism X.link Z.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    {g : KhR N k Y.diagram →ₗ[k] KhR N k Z.diagram} (h₁ : HasStableMap k Θ read S₁ f)
    (h₂ : HasStableMap k Θ read S₂ g) (hS : S.IsotopicB (S₁.stack S₂)) :
    HasStableMap k Θ read S (g.comp f) := by
  obtain ⟨T₁, φ, hT₁, rfl, hv₁⟩ := h₁
  obtain ⟨T₂, ψ, hT₂, rfl, hv₂⟩ := h₂
  refine ⟨T₁.stack T₂, φ ≫ ψ,
    hS.comp ((hT₁.stack_left S₂).comp (hT₂.stack_right T₁)), readMap_comp _ _ _ φ ψ,
    fun T a b hab hsub hT => ?_⟩
  have hl := (isPart_stack_left T₁ T₂).trans hT (by norm_num) le_rfl (by norm_num)
  have hr := (isPart_stack_right T₁ T₂).trans hT (by norm_num) (by norm_num) le_rfl
  rw [zero_mul, add_zero] at hl
  rw [one_mul, add_sub_cancel] at hr
  exact (hv₁ T a _ (by linarith) ((Icc_subset_Icc le_rfl (by linarith)).trans hsub) hl).trans
    (hv₂ T _ b (by linarith) ((Icc_subset_Icc (by linarith) le_rfl).trans hsub) hr)
    (by linarith) (by linarith)

/-- A movie is isotopic to one surface that has, during every interval of time, a stable value
whose map on homology is the map of the movie with the sign of its cobordism. -/
theorem exists_stableValue (hev : HasEventValues k Θ read) {X Y : DrawnLink}
    {S : LinkCobordism X.link Y.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (h : IsMovieMap N k X Y S f) : HasStableMap k Θ read S (sign S • f) := by
  induction h with
  | event he hS =>
    obtain ⟨S₀, φ, hS₀, hφ, hv⟩ := hev _ _ _ _ he
    exact ⟨S₀, φ, hS.comp hS₀, by rw [hφ, sign_congr hS], hv⟩
  | comp _ _ hS ih₁ ih₂ =>
    rw [sign_congr hS, sign_stack, ← smul_comp_smul]
    exact ih₁.comp ih₂ hS

variable (hΘ : Θ.IsLawful)
  (hsmall : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G : Canon.LinkCobordism X.link Y.link),
    G.IsFine → Θ.HasSmallValues G)
  (habsorb : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G : Canon.LinkCobordism X.link Y.link),
    G.IsFine → Θ.ColumnsAbsorb G)
  (hwindow : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
    G'.IsFine → Canon.LinkCobordism.WindowStep G G' →
      ∀ φ φ', Θ.HasValue G 0 X 1 Y φ → Θ.HasValue G' 0 X 1 Y φ' → φ = φ')

include hΘ hsmall habsorb hwindow in
open Canon.LinkCobordism in
/-- Surfaces isotopic relative to their ends have at most one stable value. -/
theorem stableValue_eq {X Y : Canon.DrawnDiagram} {T T' : Canon.LinkCobordism X.link Y.link}
    (h : T.IsIsotopicRelBoundary T') {φ φ' : Θ.obj X ⟶ Θ.obj Y}
    (hφ : Θ.IsStableValue T 0 X 1 Y φ) (hφ' : Θ.IsStableValue T' 0 X 1 Y φ') : φ = φ' := by
  obtain ⟨ε, hε, hJ⟩ := hφ.exists_forall_hasValue hΘ fun G hG => ⟨hsmall G hG, habsorb G hG⟩
  obtain ⟨ε', hε', hJ'⟩ := hφ'.exists_forall_hasValue hΘ fun G hG => ⟨hsmall G hG, habsorb G hG⟩
  obtain ⟨v, hv, hchains⟩ := exists_fine_chain (fun _ : Unit => h)
    (fun _ => IsSliceAt.isGenericOver_of_drawing T.slice_zero X.drawing)
    (fun _ => IsSliceAt.isGenericOver_of_drawing T.slice_one Y.drawing) (lt_min hε hε')
  obtain ⟨G, G', hTG, hTG', hG, hG', hchain⟩ := hchains ()
  obtain ⟨-, hGG'⟩ := ColumnTheory.hasValue_of_reflTransGen (Step := WindowStep)
    (fun G hG => hsmall G hG) (hwindow (X := X) (Y := Y)) hG
    (Relation.ReflTransGen.mono (fun _ _ hAB => hAB.2) _ _ hchain)
    (hJ v G (hv.mono (min_le_left _ _)) hTG hG)
  exact hGG'.unique hΘ (hsmall (X := X) (Y := Y) G' hG') (habsorb (X := X) (Y := Y) G' hG')
    (hJ' v G' (hv.mono (min_le_right _ _)) hTG' hG')

include hΘ hsmall habsorb hwindow in
/-- **Movies presenting isotopic cobordisms have equal maps.** -/
theorem movieMap_eq (hev : HasEventValues k Θ read) {X Y : DrawnLink}
    {S S' : LinkCobordism X.link Y.link} (hSS : S.IsotopicB S')
    {f g : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f)
    (hg : IsMovieMap N k X Y S' g) : f = g := by
  obtain ⟨T, φ, hT, hφ, hv⟩ := exists_stableValue hev hf
  obtain ⟨T', φ', hT', hφ', hv'⟩ := exists_stableValue hev hg
  have e : φ = φ' := stableValue_eq hΘ hsmall habsorb hwindow
    (LinkCobordism.isIsotopicRelBoundary_toSlab (hT.symm.comp (hSS.comp hT')))
    (hv T.toSlab 0 1 zero_lt_one subset_rfl T.toSlab.isPart_self)
    (hv' T'.toSlab 0 1 zero_lt_one subset_rfl T'.toSlab.isPart_self)
  rw [e, hφ', sign_congr hSS] at hφ
  exact (smul_left_cancel (sign S') hφ).symm

end FloerLinks.MovieUnique

end
