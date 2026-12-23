import Canon.AlgebraicTopology.Spectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# The universal property of the function spectrum

The function spectrum represents the maps `T ⋉ (Z ∧ X₁ ∧ ⋯ ∧ Xₙ) → Y` for the prespectra `Z` that
are tested by compact Hausdorff spaces, such as those with compactly generated levels.

## Main results

* `ComplementaryLemmas.FunctionSpectrum.evaluation`: the evaluation.
* `ComplementaryLemmas.FunctionSpectrum.isTested_of_compactlyGenerated`: prespectra with compactly
  generated levels are tested by compact Hausdorff spaces.
* `ComplementaryLemmas.FunctionSpectrum.existsUnique_curry`: the universal property.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (imageLevel piLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.FunctionSpectrum

/-- A continuous map on `P × B⁺`, constant on `P × ∞`, gives a continuous map on `B⁺` along a map
`B → P` to a compact space `P`. -/
theorem continuous_elim_graph {P B Z : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace B] [TopologicalSpace Z] {π : B → P} (hπ : Continuous π)
    (g : C(P × OnePoint B, Z)) {z₀ : Z} (hg : ∀ p, g (p, ∞) = z₀) :
    Continuous fun q : OnePoint B => q.elim z₀ fun b => g (π b, OnePoint.some b) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  induction q using OnePoint.rec with
  | coe b =>
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := b)).1 ?_
    exact (g.continuous.comp (hπ.prodMk OnePoint.continuous_coe)).continuousAt
  | infty =>
    change Filter.Tendsto _ _ (𝓝 z₀)
    refine (nhds_basis_opens z₀).tendsto_right_iff.2 fun O ⟨hz, hO⟩ => ?_
    have hcl : IsClosed (Prod.snd '' (g ⁻¹' Oᶜ)) :=
      isClosedMap_snd_of_compactSpace _ (hO.isClosed_compl.preimage g.continuous)
    have hN : (Prod.snd '' (g ⁻¹' Oᶜ))ᶜ ∈ 𝓝 (∞ : OnePoint B) :=
      hcl.isOpen_compl.mem_nhds (by
        rintro ⟨⟨p, q⟩, hp, rfl⟩
        exact hp (by rw [hg]; exact hz))
    refine Filter.mem_of_superset hN fun q hq => ?_
    induction q using OnePoint.rec with
    | infty => exact hz
    | coe b =>
      by_contra hb
      exact hq ⟨(π b, OnePoint.some b), hb, rfl⟩

/-- For a compact space `P` the map `P × B⁺ → (P × B)⁺` is continuous. -/
theorem continuous_pair {P B B' : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace B'] (j : P × B ≃ₜ B') :
    Continuous fun r : P × OnePoint B =>
      r.2.elim (∞ : OnePoint B') fun b => OnePoint.some (j (r.1, b)) := by
  refine continuous_iff_continuousAt.2 fun ⟨p, q⟩ => ?_
  induction q using OnePoint.rec with
  | coe b =>
    refine ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (p, b))).1 ?_
    exact (OnePoint.continuous_coe.comp j.continuous).continuousAt
  | infty =>
    change Filter.Tendsto _ _ (𝓝 (∞ : OnePoint B'))
    refine (nhds_basis_opens (∞ : OnePoint B')).tendsto_right_iff.2 fun O ⟨hz, hO⟩ => ?_
    have hK : IsCompact ((fun b' => (j.symm b').2) '' ((↑) ⁻¹' O : Set B')ᶜ) :=
      ((OnePoint.isOpen_def.1 hO).1 hz).image (continuous_snd.comp j.symm.continuous)
    have hN : ((↑) '' ((fun b' => (j.symm b').2) '' ((↑) ⁻¹' O : Set B')ᶜ) : Set (OnePoint B))ᶜ ∈
        𝓝 (∞ : OnePoint B) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds (by
        rintro ⟨b, -, hb⟩
        exact OnePoint.coe_ne_infty b hb)
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem hN) ?_
    rintro ⟨p', q⟩ ⟨-, hq⟩
    induction q using OnePoint.rec with
    | infty => exact hz
    | coe b =>
      by_contra hb
      exact hq ⟨b, ⟨j (p', b), hb, congrArg Prod.snd (j.symm_apply_apply (p', b))⟩, rfl⟩

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}
  {T : Type u} [TopologicalSpace T]
  {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin (n + 1) => U) U)}
  {X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {V : (IndexingSet.univ : IndexingSet U)}

variable (ξ X Y) in
/-- The evaluation `F ∧ X₁ ∧ ⋯ ∧ Xₙ → Y` of the function spectrum. -/
def evaluation : SmashFamily ξ (Fin.cons (functionObj ξ X Y) X) Y.obj where
  map t V W hW x := Y.obj.structureMap (imageLevel (ξ t) (levels (V 0) (Fin.tail V))) W
    (by rw [hW, levels, Fin.cons_self_tail])
    (Point.val (x 0) t (Fin.tail V) (fun i => x i.succ), OnePoint.some 0)
  map_base t V W hW x i hx := by
    refine (congrArg (fun y => Y.obj.structureMap _ W _ (y, OnePoint.some 0)) ?_).trans
      (Y.obj.structureMap_base _ _ _ _)
    induction i using Fin.cases with
    | zero =>
      exact congrArg (fun f : Point ξ X Y (V 0) => f.val t (Fin.tail V) fun i => x i.succ) hx
    | succ i => exact Point.map_base (x 0) t (Fin.tail V) (fun i => x i.succ) i hx
  map_structureMap t V V' hV W W' hW hW' h x a b hb := by
    have hm := apply_mem_imageLevel (ξ t) (V := levels (V 0) (Fin.tail V))
      (V' := levels (V 0) (Fin.tail V')) (y := toLp 2 (Fin.cons 0 fun i => (a i.succ : U)))
      (Fin.cases ⟨(V 0).1.zero_mem, (V 0).1ᗮ.zero_mem⟩ fun i => (a i.succ).2)
    have hl := imageLevel_mono (ξ t) (cons_mono (le_refl (V 0).1) fun i => hV i.succ)
    refine (congrArg (fun y => Y.obj.structureMap _ W' _
      (firstMap (Y.obj.pullback (ξ t).toLinearIsometry) (hV 0) (Fin.tail V') y
        (OnePoint.some (a 0)), OnePoint.some 0))
      (Point.map_structureMap (x 0) t (Fin.tail V) (Fin.tail V') (fun i => hV i.succ) hl
        (fun i => x i.succ) (fun i => a i.succ) ⟨_, hm⟩ rfl)).trans ?_
    refine (congrArg (fun y => Y.obj.structureMap _ W' _ (y, OnePoint.some 0))
      (Y.obj.structureMap_trans _ _ _ _ _ _ _ _)).trans ?_
    refine (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).symm
    refine congrArg (fun c => Y.obj.structureMap _ W' _ (_, OnePoint.some c)) (Subtype.ext ?_)
    change ξ t (toLp 2 (Fin.cons 0 fun i => (a i.succ : U))) +
      ξ t (toLp 2 (Fin.cons (a 0 : U) 0)) + 0 = 0 + (b : U)
    rw [hb, add_zero, zero_add]
    refine ((ξ t).toLinearIsometry.map_add _ _).symm.trans (congrArg (ξ t)
      (PiLp.ext (Fin.cases ?_ fun i => ?_)))
    · exact zero_add _
    · exact add_zero _
  continuous_map P _ _ _ t V W hW x := by
    obtain ⟨V₀, V', rfl⟩ : ∃ V₀ V', V = levels V₀ V' :=
      ⟨V 0, Fin.tail V, (Fin.cons_self_tail V).symm⟩
    let τ : Test T X := ⟨P, t, V', ⟨fun p i => x p i.succ, continuous_pi fun i =>
      (continuous_apply i.succ).comp x.continuous⟩⟩
    let f : C(P, Point ξ X Y V₀) := ⟨fun p => x p 0, (continuous_apply 0).comp x.continuous⟩
    have hS : (ThomBundle.imageSpan (ξ.comp t) (piLevel (levels V₀ V'))).1 ≤ W.1 := iSup_le hW
    let g : C(P × OnePoint (ThomBundle.Bundle (ξ.comp t) (piLevel (levels V₀ V')) W),
        Y.obj.space W) :=
      ⟨fun r => (ThomSection.extend (ξ.comp t) Y hS ((f r.1).sec τ)).1 r.2,
        continuous_eval.comp ((continuous_subtype_val.comp
          ((ThomSection.extend (ξ.comp t) Y hS).continuous.comp ((continuous_sec τ).comp
            (f.continuous.comp continuous_fst)))).prodMk continuous_snd)⟩
    refine (continuous_elim_graph (continuous_fst.comp continuous_subtype_val) g
      fun p => (ThomSection.extend (ξ.comp t) Y hS ((f p).sec τ)).2).congr fun q => ?_
    induction q using OnePoint.rec with
    | infty => rfl
    | coe b =>
      refine (ThomSection.extend_apply (ξ.comp t) Y hS ((f b.1.1).sec τ) b).trans ?_
      refine congrArg (fun y =>
        Y.obj.structureMap _ W _ (y, OnePoint.some ⟨b.1.2, b.1.2.2, b.2⟩)) ?_
      exact ((f b.1.1).eval_sec τ b.1.1).trans (Y.obj.structureMap_self _ _).symm

/-- The function on the Thom space over a test space that has the given values. -/
def thomFun {τ : Test T X} (y : ∀ p : τ.P, Y.obj.space (imageLevel (ξ (τ.t p)) (levels V τ.V)))
    (q : OnePoint (ThomBundle.Bundle (ξ.comp τ.t) (piLevel (levels V τ.V))
      (ThomBundle.imageSpan (ξ.comp τ.t) (piLevel (levels V τ.V))))) :
    Y.obj.space (ThomBundle.imageSpan (ξ.comp τ.t) (piLevel (levels V τ.V))) :=
  q.elim (Y.obj.base _) fun b => Y.obj.structureMap _ _
    (ThomBundle.map_le_imageSpan (ξ.comp τ.t) (piLevel (levels V τ.V)) b.1.1)
    (y b.1.1, OnePoint.some ⟨b.1.2, b.1.2.2, b.2⟩)

/-- A family of values that is continuous on the Thom space is a section. -/
theorem eval_mk {τ : Test T X}
    (y : ∀ p : τ.P, Y.obj.space (imageLevel (ξ (τ.t p)) (levels V τ.V)))
    (hy : Continuous (thomFun y)) (p : τ.P) :
    Sec.eval (⟨⟨thomFun y, hy⟩, rfl⟩ : Sec ξ Y τ V) p = y p := by
  refine (Y.property _ _ (ThomBundle.map_le_imageSpan (ξ.comp τ.t) _ p)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (ThomSection.structureMap_evalLevel (ξ.comp τ.t) Y _ p _ w).trans ?_
  induction w using OnePoint.rec with
  | infty => exact (Y.obj.structureMap_infty _ _ _ _).symm
  | coe w => rfl

/-- A section is the function with its values. -/
theorem thomFun_eval {τ : Test T X} (s : Sec ξ Y τ V) : thomFun s.eval = s.1 := by
  funext q
  induction q using OnePoint.rec with
  | infty => exact s.2.symm
  | coe b => exact (ThomSection.apply_eq_structureMap_evalLevel (ξ.comp τ.t) Y _ s b).symm

/-- The point `(z, x₁, …, xₙ)` of `Z(V) × X₁(V₁) × ⋯ × Xₙ(Vₙ)`. -/
def consPoint {Z : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    {V' : Fin n → (IndexingSet.univ : IndexingSet U)} (z : Z.space V)
    (x : ∀ i, (X i).space (V' i)) :
    ∀ i, ((Fin.cons Z X : Fin (n + 1) → _) i).space (levels V V' i) :=
  Fin.cons (α := fun i => ((Fin.cons Z X : Fin (n + 1) → _) i).space (levels V V' i)) z x

variable {Z : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  (θ : SmashFamily ξ (Fin.cons Z X) Y.obj)

/-- The point of the function spectrum that a map `Z ∧ X₁ ∧ ⋯ ∧ Xₙ → Y` gives at a point of `Z`. -/
def curryPoint (z : Z.space V) : Point ξ X Y V where
  val t V' x := θ.map t (levels V V') _ rfl (consPoint z x)
  map_base t V' x i hx := θ.map_base t _ _ _ _ i.succ hx
  map_structureMap t V' V'' h h' x a b hb := by
    refine Eq.trans ?_ (θ.map_structureMap t (levels V V') (levels V V'') (cons_mono le_rfl h) _ _
      rfl rfl h' (consPoint z x)
      (Fin.cons (α := fun i => ↥((levels V V'' i).1 ⊓ (levels V V' i).1ᗮ)) 0 a) b
      (hb.trans (congrArg (ξ t) (PiLp.ext (Fin.cases rfl fun _ => rfl)))))
    refine congrArg (θ.map t (levels V V'') _ rfl) (funext (Fin.cases ?_ fun _ => rfl))
    exact (Z.structureMap_self V z).symm
  exists_section τ := by
    refine ⟨_, eval_mk (fun p => θ.map (τ.t p) (levels V τ.V) _ rfl (consPoint z (τ.x p))) ?_⟩
    exact θ.continuous_map τ.P τ.t (levels V τ.V) _ (ThomBundle.map_le_imageSpan (ξ.comp τ.t) _)
      ⟨fun p => consPoint z (τ.x p), continuous_pi (Fin.cases continuous_const fun i =>
        (continuous_apply i).comp τ.x.continuous)⟩

/-- The section of a point of the function spectrum given by a map `Z ∧ X₁ ∧ ⋯ ∧ Xₙ → Y`. -/
theorem sec_curryPoint (τ : Test T X) (z : Z.space V) (q) : ((curryPoint θ z).sec τ).1 q =
    thomFun (fun p => θ.map (τ.t p) (levels V τ.V) _ rfl (consPoint z (τ.x p))) q := by
  rw [← thomFun_eval]
  exact congrFun (congrArg thomFun (funext ((curryPoint θ z).eval_sec τ))) q

/-- The points of the function spectrum given by a map `Z ∧ X₁ ∧ ⋯ ∧ Xₙ → Y` depend continuously on
the point of `Z` along compact Hausdorff spaces. -/
theorem continuous_curryPoint {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (z : C(P, Z.space V)) : Continuous fun p => curryPoint θ (z p) := by
  refine continuous_point fun τ => continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  let W := ThomBundle.imageSpan (ξ.comp τ.t) (piLevel (levels V τ.V))
  let j : P × ThomBundle.Bundle (ξ.comp τ.t) (piLevel (levels V τ.V)) W ≃ₜ
      {r : (P × τ.P) × W.1 // (r.2 : U) ∈ (imageLevel (ξ (τ.t r.1.2)) (levels V τ.V)).1ᗮ} :=
    { toFun := fun r => ⟨((r.1, r.2.1.1), r.2.1.2), r.2.2⟩
      invFun := fun r => (r.1.1.1, ⟨(r.1.1.2, r.1.2), r.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ((θ.continuous_map (P × τ.P) (τ.t.comp .snd) (levels V τ.V) W
    (fun p => ThomBundle.map_le_imageSpan (ξ.comp τ.t) _ p.2)
    ⟨fun p => consPoint (z p.1) (τ.x p.2), continuous_pi (Fin.cases
      (z.continuous.comp continuous_fst) fun i =>
        (continuous_apply i).comp (τ.x.continuous.comp continuous_snd))⟩).comp
      (continuous_pair j)).congr ?_
  rintro ⟨p, q⟩
  refine Eq.trans ?_ (sec_curryPoint θ τ (z p) q).symm
  induction q using OnePoint.rec with
  | infty => rfl
  | coe b => rfl

/-- The points of the function spectrum given by a map `Z ∧ X₁ ∧ ⋯ ∧ Xₙ → Y` respect the structure
maps of `Z`. -/
theorem curryPoint_structureMap {V₁ : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V₁.1)
    (z : Z.space V) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) :
    curryPoint θ (Z.structureMap V V₁ h (z, a)) = (curryPoint θ z).suspend h a := by
  refine Point.ext (funext fun t => funext fun V' => funext fun x => ?_)
  induction a using OnePoint.rec with
  | infty =>
    refine (θ.map_base t (levels V₁ V') _ rfl _ 0 (Z.structureMap_infty V V₁ h z)).trans ?_
    exact ((Y.obj.pullback (ξ t).toLinearIsometry).structureMap_infty _ _ _ _).symm
  | coe a =>
    refine Eq.trans ?_ ((θ.map_structureMap t (levels V V') (levels V₁ V')
      (cons_mono h fun _ => le_rfl) _ _ rfl rfl
      (imageLevel_mono (ξ t) (cons_mono h fun _ => le_rfl)) (consPoint z x)
      (Fin.cons (α := fun i => ↥((levels V₁ V' i).1 ⊓ (levels V V' i).1ᗮ)) a 0)
      ⟨ξ t (toLp 2 (Fin.cons (a : U) 0)), apply_mem_imageLevel _ (Fin.cases a.2 fun i =>
        ⟨(V' i).1.zero_mem, (V' i).1ᗮ.zero_mem⟩)⟩
      (congrArg (ξ t) (PiLp.ext (Fin.cases rfl fun _ => rfl)))))
    refine congrArg (θ.map t (levels V₁ V') _ rfl) (funext (Fin.cases rfl fun i => ?_))
    exact ((X i).structureMap_self (V' i) (x i)).symm

/-- A prespectrum with compactly generated levels is tested by compact Hausdorff spaces. -/
theorem isTested_of_compactlyGenerated [∀ V, UCompactlyGeneratedSpace.{u} (Z.space V)] :
    IsTested Z :=
  fun _ φ _ _ h V => continuous_from_uCompactlyGeneratedSpace (φ V) fun S g => h V S g

/-- The map to the function spectrum given by a map `Z ∧ X₁ ∧ ⋯ ∧ Xₙ → Y`, for a prespectrum `Z`
tested by compact Hausdorff spaces. -/
def curry (hZ : IsTested Z) : Z ⟶ functionObj ξ X Y where
  map V := ⟨curryPoint θ, hZ (functionSpectrum ξ X Y) (fun _ => curryPoint θ)
    (fun _ => Point.ext (funext fun t => funext fun V' => funext fun _ =>
      θ.map_base t (levels _ V') _ rfl _ 0 rfl))
    (fun _ _ h => curryPoint_structureMap θ h)
    (fun _ _ _ _ _ z => continuous_curryPoint θ z) V⟩
  map_base _ := Point.ext (funext fun t => funext fun V' => funext fun _ =>
    θ.map_base t (levels _ V') _ rfl _ 0 rfl)
  map_structureMap _ _ h p := curryPoint_structureMap θ h p.1 p.2

variable (X) in
/-- The maps `φ : Z → Z'` and the identities of the `Xᵢ`. -/
def consHom {Z' : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (φ : Z ⟶ Z') :
    ∀ i, (Fin.cons Z X : Fin (n + 1) → _) i ⟶ (Fin.cons Z' X : Fin (n + 1) → _) i :=
  Fin.cases φ fun _ => 𝟙 _

/-- The values of the evaluation after a map to the function spectrum. -/
theorem evaluation_consHom (φ : Z ⟶ functionObj ξ X Y) (t : T)
    (V' : Fin n → (IndexingSet.univ : IndexingSet U))
    (x : ∀ i, ((Fin.cons Z X : Fin (n + 1) → _) i).space (levels V V' i)) :
    (evaluation ξ X Y).map t (levels V V') _ rfl
        (fun i => (consHom X φ i).map (levels V V' i) (x i)) =
      Point.val (φ.map V (x 0)) t V' fun i => x i.succ :=
  Y.obj.structureMap_self _ _

/-- The universal property of the function spectrum: for a prespectrum `Z` tested by compact
Hausdorff spaces, for instance one with compactly generated levels, every map
`Z ∧ X₁ ∧ ⋯ ∧ Xₙ → Y` is the evaluation after exactly one map from `Z` to the function spectrum. -/
theorem existsUnique_curry (hZ : IsTested Z) :
    ∃! φ : Z ⟶ functionObj ξ X Y, ∀ t V W hW x,
      (evaluation ξ X Y).map t V W hW (fun i => (consHom X φ i).map (V i) (x i)) =
        θ.map t V W hW x := by
  refine ⟨curry θ hZ, fun t V W hW x => ?_, fun φ hφ => Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun z => Point.ext (funext fun t => funext fun V' => funext fun x => ?_))⟩
  · obtain ⟨V₀, V', rfl⟩ : ∃ V₀ V', V = levels V₀ V' :=
      ⟨V 0, Fin.tail V, (Fin.cons_self_tail V).symm⟩
    obtain rfl : W = imageLevel (ξ t) (levels V₀ V') := Subtype.ext hW
    refine (evaluation_consHom (curry θ hZ) t V' x).trans ?_
    exact congrArg (θ.map t (levels V₀ V') _ rfl) (funext (Fin.cases rfl fun _ => rfl))
  · exact (evaluation_consHom φ t V' (consPoint z x)).symm.trans (hφ t (levels V V') _ rfl _)

end ComplementaryLemmas.FunctionSpectrum
