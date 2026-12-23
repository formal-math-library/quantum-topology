/-
Tests for the pull-back of a principal bundle with discrete structure group.
-/
import Canon.FiniteGauge.Pullback
import Canon.FiniteGauge.PrincipalBundle.Sanity

/-!
# Tests for `FiniteGauge.PrincipalBundleB.pullback`

* The characterisation: the pull-back `f^*P` comes with a continuous map of total spaces to
  `P` which commutes with the group, covers `f` and is bijective on every fibre; and every
  bundle over `Y` with a continuous map to `P` which commutes with the group and covers `f` is
  isomorphic to `f^*P`.  So the pull-back is determined up to isomorphism.
* Values: the pull-back along the identity is the bundle; pull-backs compose; the pull-back of
  a trivial bundle is trivial; the pull-back along a constant map is trivial.
* The diagonal: the pull-back `π^*P` of a bundle along its own projection `π` is the fibre
  product of `P` with itself over the base; its canonical section is the diagonal map
  `e ↦ (e, e)`, and by it `π^*P` is trivial, the pair `(e, g)` of the product of `P` with the
  group corresponding to the pair `(e, e · g)`.
* The restriction: along an embedding the pull-back is isomorphic to the part of the bundle
  over the image.
* Examples: the connected double cover of the circle pulled back along the identity is not
  trivial, along a constant map and along the doubling map it is, and along the tripling map,
  which is not injective, it is not.
-/

namespace FiniteGauge

namespace PrincipalBundleB

universe u v

open CategoryTheory MulOpposite Topology

section General

variable {Γ : Type v} [Group Γ] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The projection of the pull-back `f^*P` sends the pair `(y, e)` to `y`, and `f y` is the
image of `e` in the base of `P`. -/
theorem apply_pullback_proj (P : PrincipalBundleB Γ X) (f : C(Y, X))
    (q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}) :
    (P.pullback f).proj q = q.1.1 ∧ f ((P.pullback f).proj q) = P.proj q.1.2 :=
  ⟨rfl, q.2⟩

/-- Property. The pull-back `f^*P` comes with a map of total spaces to `P`, the second
coordinate, which is continuous, commutes with the action of the group, covers `f`, and maps
the fibre of `f^*P` over every point `y` bijectively onto the fibre of `P` over `f y`. -/
theorem exists_map_pullback (P : PrincipalBundleB Γ X) (f : C(Y, X)) :
    ∃ F : (P.pullback f).TotalSpace → P.TotalSpace, Continuous F ∧
      (∀ (g : Γᵐᵒᵖ) (q : (P.pullback f).TotalSpace), F (g • q) = g • F q) ∧
      (∀ q : (P.pullback f).TotalSpace, P.proj (F q) = f ((P.pullback f).proj q)) ∧
      ∀ y : Y, Set.BijOn F ((P.pullback f).proj ⁻¹' {y}) (P.proj ⁻¹' {f y}) := by
  refine ⟨fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2,
    continuous_snd.comp continuous_subtype_val, fun _ _ => rfl, fun q => q.2.symm, fun y => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have h1 : q.1.1 = y := hq
    change P.proj q.1.2 = f y
    rw [← q.2, h1]
  · intro q hq q' hq' h
    have h1 : q.1.1 = y := hq
    have h2 : q'.1.1 = y := hq'
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
  · intro e he
    exact ⟨⟨(y, e), (show P.proj e = f y from he).symm⟩, rfl, rfl⟩

/-- Property. The pull-back is determined by its universal property: a principal bundle `Q`
over `Y` with a continuous map of total spaces to `P` which commutes with the action of the
group and covers `f` is isomorphic to the pull-back `f^*P`. -/
theorem nonempty_iso_pullback_of_map (P : PrincipalBundleB Γ X) (f : C(Y, X))
    (Q : PrincipalBundleB Γ Y) (F : Q.TotalSpace → P.TotalSpace) (hF : Continuous F)
    (hsmul : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hproj : ∀ e : Q.TotalSpace, P.proj (F e) = f (Q.proj e)) :
    Nonempty (Q ≅ P.pullback f) := by
  let φ : Q ⟶ P.pullback f :=
    { toFun := fun e => (⟨(Q.proj e, F e), (hproj e).symm⟩ :
        {q : Y × P.TotalSpace // f q.1 = P.proj q.2})
      continuous_toFun := Continuous.subtype_mk
        (Q.isQuotientCoveringMap.continuous.prodMk hF) _
      map_smul' := fun g e => Subtype.ext
        (Prod.ext (Q.isQuotientCoveringMap.map_smul g) (hsmul g e))
      proj_toFun := fun _ => rfl }
  have := hom_isIso φ
  exact ⟨asIso φ⟩

/-- Value. The pull-back along the identity map is the bundle itself, up to isomorphism. -/
theorem nonempty_pullback_id_iso (P : PrincipalBundleB Γ X) :
    Nonempty (P.pullback (ContinuousMap.id X) ≅ P) := by
  obtain ⟨e⟩ := P.nonempty_iso_pullback_of_map (ContinuousMap.id X) P id continuous_id
    (fun _ _ => rfl) fun _ => rfl
  exact ⟨e.symm⟩

/-- Property. Pull-backs compose: the pull-back along `g` of the pull-back along `f` is the
pull-back along the composition of `g` and `f`. -/
theorem nonempty_pullback_pullback_iso (P : PrincipalBundleB Γ X) (f : C(Y, X)) (g : C(Z, Y)) :
    Nonempty ((P.pullback f).pullback g ≅ P.pullback (f.comp g)) := by
  obtain ⟨F, hF, hFs, hFp, -⟩ := P.exists_map_pullback f
  obtain ⟨G, hG, hGs, hGp, -⟩ := (P.pullback f).exists_map_pullback g
  refine P.nonempty_iso_pullback_of_map (f.comp g) ((P.pullback f).pullback g) (F ∘ G)
    (hF.comp hG) (fun a e => ?_) fun e => ?_
  · rw [Function.comp_apply, hGs, hFs]
    rfl
  · rw [Function.comp_apply, hFp, hGp]
    rfl

/-- Value. The pull-back of the trivial bundle is the trivial bundle. -/
theorem nonempty_pullback_trivial_iso (f : C(Y, X)) :
    Nonempty ((trivial Γ X).pullback f ≅ trivial Γ Y) := by
  rw [nonempty_iso_trivial_iff]
  refine ⟨fun y => (⟨(y, ((f y, 1) : X × Γ)), rfl⟩ :
    {q : Y × (trivial Γ X).TotalSpace // f q.1 = (trivial Γ X).proj q.2}), ?_, fun _ => rfl⟩
  let _ : TopologicalSpace Γ := ⊥
  exact Continuous.subtype_mk (continuous_id.prodMk
    ((f.continuous.prodMk continuous_const : Continuous fun y : Y => ((f y, 1) : X × Γ)))) _

/-- Value. The pull-back along a constant map is a trivial bundle, whatever the bundle. -/
theorem nonempty_pullback_const_iso (P : PrincipalBundleB Γ X) (x : X) :
    Nonempty (P.pullback (ContinuousMap.const Y x) ≅ trivial Γ Y) := by
  rw [nonempty_iso_trivial_iff]
  obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective x
  exact ⟨fun y => (⟨(y, e), he.symm⟩ :
      {q : Y × P.TotalSpace // (ContinuousMap.const Y x) q.1 = P.proj q.2}),
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _, fun _ => rfl⟩

/-- Property. A continuous lift of `f` to the total space of `P` trivialises the pull-back
`f^*P`: the pull-back has a continuous section exactly when `f` lifts. -/
theorem nonempty_pullback_iso_trivial_iff (P : PrincipalBundleB Γ X) (f : C(Y, X)) :
    Nonempty (P.pullback f ≅ trivial Γ Y) ↔
      ∃ s : Y → P.TotalSpace, Continuous s ∧ ∀ y, P.proj (s y) = f y := by
  rw [nonempty_iso_trivial_iff]
  constructor
  · rintro ⟨s, hs, hsy⟩
    refine ⟨fun y => (s y : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}).1.2,
      continuous_snd.comp (continuous_subtype_val.comp hs), fun y => ?_⟩
    have h1 : (s y : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}).1.1 = y := hsy y
    rw [← (s y : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}).2, h1]
  · rintro ⟨s, hs, hsy⟩
    exact ⟨fun y => (⟨(y, s y), (hsy y).symm⟩ : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}),
      Continuous.subtype_mk (continuous_id.prodMk hs) _, fun _ => rfl⟩

/-- The restriction. Along an embedding the pull-back is the restriction of the bundle: it is
isomorphic to the part of the total space that lies over the image. -/
theorem nonempty_restrict_iso_pullback (P : PrincipalBundleB Γ X) {ι : Y → X}
    (hι : IsEmbedding ι) : Nonempty (P.restrict hι ≅ P.pullback ⟨ι, hι.continuous⟩) :=
  P.nonempty_iso_pullback_of_map ⟨ι, hι.continuous⟩ (P.restrict hι)
    (fun e : P.proj ⁻¹' Set.range ι => (e : P.TotalSpace)) continuous_subtype_val
    (fun _ _ => rfl) fun e => (P.apply_restrict_proj hι e).symm

end General

section Diagonal

variable {Γ : Type v} [Group Γ] {X : Type (max u v)} [TopologicalSpace X]

/-- Property. **The diagonal section.**  The pull-back of a principal bundle `P` along its own
projection `π`, a bundle over the total space of `P`, has a canonical continuous section, the
diagonal: it sends a point `e` of `P` to the point of `π^*P` over `e` which the canonical map
from `π^*P` to `P` sends back to `e`. -/
theorem exists_diagonal_section_pullback_proj (P : PrincipalBundleB Γ X) :
    ∃ (F : (P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).TotalSpace → P.TotalSpace)
      (s : P.TotalSpace → (P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).TotalSpace),
      Continuous F ∧ (∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q) ∧
        (∀ q, P.proj (F q) =
          P.proj ((P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).proj q)) ∧
        Continuous s ∧
        (∀ e, (P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).proj (s e) = e) ∧
        ∀ e, F (s e) = e := by
  refine ⟨fun q : {q : P.TotalSpace × P.TotalSpace // P.proj q.1 = P.proj q.2} => q.1.2,
    fun e => (⟨(e, e), rfl⟩ : {q : P.TotalSpace × P.TotalSpace // P.proj q.1 = P.proj q.2}),
    continuous_snd.comp continuous_subtype_val, fun _ _ => rfl, fun q => q.2.symm,
    Continuous.subtype_mk (continuous_id.prodMk continuous_id) _, fun _ => rfl, fun _ => rfl⟩

/-- Value. Under the identification of `π^*P` with the fibre product of `P` with itself over
the base, the canonical section is the diagonal map `e ↦ (e, e)`; it is continuous. -/
theorem exists_section_pullback_proj_eq_diagonal (P : PrincipalBundleB Γ X) :
    ∃ s : P.TotalSpace → {q : P.TotalSpace × P.TotalSpace // P.proj q.1 = P.proj q.2},
      Continuous s ∧
        (∀ e, (P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).proj (s e) = e) ∧
        ∀ e, (s e).1 = (e, e) :=
  ⟨fun e => ⟨(e, e), rfl⟩, Continuous.subtype_mk (continuous_id.prodMk continuous_id) _,
    fun _ => rfl, fun _ => rfl⟩

/-- Value. **The pull-back of a bundle along its own projection is trivial**: `π^*P` is
isomorphic to the product of the total space of `P` with the group, by the diagonal section,
whatever the bundle `P`. -/
theorem nonempty_pullback_proj_iso_trivial (P : PrincipalBundleB Γ X) :
    Nonempty (P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩ ≅
      trivial Γ P.TotalSpace) :=
  (P.nonempty_pullback_iso_trivial_iff _).mpr ⟨fun e => e, continuous_id, fun _ => rfl⟩

/-- Value. The trivialisation by the diagonal: there is an isomorphism from the product of the
total space of `P` with the group onto `π^*P` under which the pair `(e, g)` goes to the point
over `e` that the canonical map to `P` sends to `e · g`; the fibre product of `P` with itself
over the base is the set of the pairs `(e, e · g)`. -/
theorem exists_iso_trivial_pullback_proj (P : PrincipalBundleB Γ X) :
    ∃ (φ : trivial Γ P.TotalSpace ≅ P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩)
      (F : (P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).TotalSpace → P.TotalSpace),
      Continuous F ∧ (∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q) ∧
        (∀ q, P.proj (F q) =
          P.proj ((P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩).proj q)) ∧
        ∀ (e : P.TotalSpace) (g : Γ), F (Hom.toFun φ.hom ((e, g) : P.TotalSpace × Γ)) =
          op g • e := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let f : trivial Γ P.TotalSpace ⟶ P.pullback ⟨P.proj, P.isQuotientCoveringMap.continuous⟩ :=
    { toFun := fun p : P.TotalSpace × Γ =>
        (⟨(p.1, op p.2 • p.1), (P.isQuotientCoveringMap.map_smul (op p.2)).symm⟩ :
          {q : P.TotalSpace × P.TotalSpace // P.proj q.1 = P.proj q.2})
      continuous_toFun := Continuous.subtype_mk (continuous_fst.prodMk
        (continuous_prod_of_discrete_right.mpr fun g =>
          P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul (op g))) _
      map_smul' := fun a p => Subtype.ext (Prod.ext rfl (by
        change op ((show P.TotalSpace × Γ from p).2 * a.unop) • (show P.TotalSpace × Γ from p).1 =
          a • (op (show P.TotalSpace × Γ from p).2 • (show P.TotalSpace × Γ from p).1)
        rw [op_mul, mul_smul, op_unop]))
      proj_toFun := fun _ => rfl }
  have := hom_isIso f
  exact ⟨asIso f,
    fun q : {q : P.TotalSpace × P.TotalSpace // P.proj q.1 = P.proj q.2} => q.1.2,
    continuous_snd.comp continuous_subtype_val, fun _ _ => rfl, fun q => q.2.symm,
    fun _ _ => rfl⟩

end Diagonal

section Circle

/-- Example. The connected double cover of the circle, pulled back along the identity, is not
a trivial bundle: the pull-back remembers the bundle. -/
theorem not_nonempty_pullback_id_circleDoubleCover_iso_trivial :
    ¬ Nonempty (circleDoubleCover.pullback (ContinuousMap.id (AddCircle (1 : ℝ))) ≅
      trivial CircleTwoTorsion (AddCircle (1 : ℝ))) := by
  rintro ⟨e⟩
  obtain ⟨e'⟩ := circleDoubleCover.nonempty_pullback_id_iso
  exact circleDoubleCover_not_trivial ⟨e'.symm ≪≫ e⟩

/-- Example. The connected double cover of the circle, pulled back along a constant map, is a
trivial bundle: the pull-back depends on the map. -/
theorem nonempty_pullback_const_circleDoubleCover_iso_trivial (x : AddCircle (1 : ℝ)) :
    Nonempty (circleDoubleCover.pullback (ContinuousMap.const (AddCircle (1 : ℝ)) x) ≅
      trivial CircleTwoTorsion (AddCircle (1 : ℝ))) :=
  circleDoubleCover.nonempty_pullback_const_iso x

/-- Example. The connected double cover of the circle, pulled back along the doubling map,
its own projection, is a trivial bundle: the identity of the circle is a lift of the doubling
map. -/
theorem nonempty_pullback_double_circleDoubleCover_iso_trivial :
    Nonempty (circleDoubleCover.pullback
        ⟨fun x : AddCircle (1 : ℝ) => 2 • x, continuous_nsmul 2⟩ ≅
      trivial CircleTwoTorsion (AddCircle (1 : ℝ))) :=
  (circleDoubleCover.nonempty_pullback_iso_trivial_iff _).mpr
    ⟨fun x => x, continuous_id, fun _ => rfl⟩

/-- Example. The connected double cover of the circle, pulled back along the tripling map, is
not a trivial bundle: a lift `s` of the tripling map to the double cover, `2 • s x = 3 • x`,
would give the continuous half `x ↦ s x - x` of a point of the circle.  The tripling map is
not injective: this pull-back is not the restriction to a subspace. -/
theorem not_nonempty_pullback_triple_circleDoubleCover_iso_trivial :
    ¬ Nonempty (circleDoubleCover.pullback
        ⟨fun x : AddCircle (1 : ℝ) => 3 • x, continuous_nsmul 3⟩ ≅
      trivial CircleTwoTorsion (AddCircle (1 : ℝ))) := by
  rw [nonempty_pullback_iso_trivial_iff]
  rintro ⟨s, hs, hsy⟩
  let t : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := s
  have ht : Continuous t := hs
  refine not_exists_continuous_half ⟨fun x => t x - x, ht.sub continuous_id, fun x => ?_⟩
  have h : 2 • t x = 3 • x := hsy x
  rw [smul_sub, h]
  abel

end Circle

end PrincipalBundleB

end FiniteGauge
