import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal
import Canon.CobordismLow.Structured.Proofs.Frames.Restrict
import Canon.CobordismLow.Structured.Proofs.Frames.Retractable
import Canon.Lemmas.CobordismLow.CW.DiscLift
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Mathlib.Topology.Homotopy.Contractible

/-!
# Frames over a contractible set with a section

For a principal bundle of the orthogonal group and a set `S` of the base, the orbits of framed
bordisms and points over `S` are those of the part of the total space over `S`, and the bordisms
with fields of classes over `S` are the bordisms with fields of classes of that part.  When `S` is
contractible and the bundle has a section over it, that part retracts equivariantly onto one
orbit, so the map from the orbits to the bordisms with classes is a weak equivalence.

## Main results

* `CobordismLow.isWeakEquivalence_restrictMap_frameFieldMap_of_contractible`
* `CobordismLow.isLocal_restrictMap_frameFieldMap_of_contractible`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open scoped unitInterval

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)} {S : Set X}
  (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P)

/-- The orbits of the part over a set, in the orbits over it. -/
theorem mem_pointOrbitsOver_pointOrbitsMap (hA : ∀ p, p ∈ A ↔ π p ∈ S) {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} (z : ((pointOrbits (n := n) A).obj d).obj L) :
    (pointOrbitsOver π (extSub S)).Mem
      (((pointOrbitsMap (n := n) (inclPoint A) (inclPoint_smul A)).app d).app L z) := by
  induction z using Quot.ind with
  | _ w => exact ⟨w.1, _, rfl, fun s =>
      (hA _).1 ((show C(extSimplexTop.obj L.unop, A) from w.2) s).2⟩

/-- The orbits over a set are the orbits of the part over it. -/
theorem isIso_lift_pointOrbitsMap (hA : ∀ p, p ∈ A ↔ π p ∈ S) (d : Local.Index n) :
    IsIso ((Local.Sub.lift (pointOrbitsMap (n := n) (inclPoint A) (inclPoint_smul A))
      (pointOrbitsOver π (extSub S)) (mem_pointOrbitsOver_pointOrbitsMap A hA)).app d) := by
  have : ∀ L, IsIso (((Local.Sub.lift (pointOrbitsMap (n := n) (inclPoint A) (inclPoint_smul A))
      (pointOrbitsOver π (extSub S)) (mem_pointOrbitsOver_pointOrbitsMap A hA)).app d).app L) := by
    intro L
    refine (isIso_iff_bijective _).2 ⟨fun z w h => ?_, fun v => ?_⟩
    · induction z using Quot.ind with
      | _ z => induction w using Quot.ind with
        | _ w =>
          obtain ⟨x, u⟩ := z
          obtain ⟨y, u'⟩ := w
          let a : C(extSimplexTop.obj L.unop, A) := u
          let b : C(extSimplexTop.obj L.unop, A) := u'
          obtain ⟨g, hg⟩ : ∃ g, (y, (inclPoint A).comp b) =
              (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
                (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x,
                smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
                  (Matrix.orthogonalGroup (Fin n) ℝ))
                  (ContinuousMap.yonedaPresheaf extSimplexTop P) g ((inclPoint A).comp a)) :=
            PairOrbit.rel_of_mk_eq (congrArg Subtype.val h :)
          refine Quot.sound ⟨g, Prod.ext (Prod.ext_iff.1 hg).1 ?_⟩
          exact ContinuousMap.ext fun s => Subtype.ext
            (DFunLike.congr_fun (Prod.ext_iff.1 hg).2 s)
    · obtain ⟨_, x, u, rfl, hu⟩ := v
      refine ⟨Quot.mk _ (x, (⟨fun s => ⟨(show C(extSimplexTop.obj L.unop, P) from u) s,
        (hA _).2 (hu s)⟩, Continuous.subtype_mk
          (show C(extSimplexTop.obj L.unop, P) from u).continuous _⟩ :
            C(extSimplexTop.obj L.unop, A))), rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- A contractible set with a section gives an equivariant retraction of the part over it. -/
theorem exists_retraction_of_contractible
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    (hA : ∀ p, p ∈ A ↔ π p ∈ S) [ContractibleSpace S] {s : S → P} (hs : Continuous s)
    (hsπ : ∀ x, π (s x) = x) :
    ∃ (p₀ : A) (φ : C(A, Matrix.orthogonalGroup (Fin n) ℝ)) (L : C(I × A, A)),
      (∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p) ∧ φ p₀ = 1 ∧
        (∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, L (t, g • p) = g • L (t, p)) ∧
          (∀ p, L (0, p) = p) ∧ ∀ p, L (1, p) = φ p • p₀ := by
  let q : C(A, S) := ⟨fun p => ⟨π p.1, (hA _).1 p.2⟩,
    (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hq : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, q (g • p) = q p := fun g p =>
    Subtype.ext (h.map_smul g p.1)
  let sec : C(S, A) := ⟨fun x => ⟨s x, (hA _).2 ((hsπ x).symm ▸ x.2)⟩, hs.subtype_mk _⟩
  have hqsec : ∀ x, q (sec x) = x := fun x => Subtype.ext (hsπ x)
  obtain ⟨φ, hφ⟩ := exists_continuous_smul_eq h
    ((inclPoint A).comp (sec.comp q)) (inclPoint A) fun p => hsπ (q p)
  have hφA : ∀ p, φ p • sec (q p) = p := fun p => Subtype.ext (hφ p)
  have hφg : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p := fun g p => by
    refine eq_of_smul_eq_smul h (p := s (q p)) ?_
    rw [mul_smul, show φ p • s (q p) = p.1 from hφ p]
    exact (congrArg (fun x => φ (g • p) • s x) (hq g p).symm).trans (hφ (g • p))
  obtain ⟨x₁, ⟨H⟩⟩ := id_nullhomotopic S
  have hφsec : φ (sec x₁) = 1 := by
    refine eq_of_smul_eq_smul h (p := s x₁) ?_
    rw [one_smul]
    exact (congrArg (fun x => φ (sec x₁) • s x) (hqsec x₁).symm).trans (hφ (sec x₁))
  refine ⟨sec x₁, φ, ⟨fun z => φ z.2 • sec (H (z.1, q z.2)), (φ.continuous.comp continuous_snd).smul
    (sec.continuous.comp (H.continuous.comp (continuous_fst.prodMk
      (q.continuous.comp continuous_snd))))⟩, hφg, hφsec, fun t g p => ?_, fun p => ?_, fun p => ?_⟩
  · show φ (g • p) • sec (H (t, q (g • p))) = g • φ p • sec (H (t, q p))
    rw [hφg, hq, mul_smul]
  · show φ p • sec (H (0, q p)) = p
    rw [H.apply_zero]
    exact hφA p
  · show φ p • sec (H (1, q p)) = φ p • sec x₁
    rw [H.apply_one]
    rfl

variable (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
  (hA : ∀ p, p ∈ A ↔ π p ∈ S) [ContractibleSpace S]
  (hsec : ∃ s : S → P, Continuous s ∧ ∀ x, π (s x) = x)
  (hmaps : Local.Sub.MapsInto (frameFieldMap (n := n) P) (pointOrbitsOver π (extSub S))
    (Opens.valueSub (structureClassType n P) (classesOver A)))

omit [ContractibleSpace S] in
include hA in
/-- The comparison over a set is the comparison of the part over it, followed by isomorphisms. -/
theorem exists_isIso_comp_frameFieldMap (d : Local.Index n) :
    ∃ (u : (pointOrbits (n := n) A).obj d ⟶
        (pointOrbitsOver π (extSub S)).toDiagram.obj d)
            (v : (Opens.fieldBord (structureClassType n A)).obj d ⟶
        (Opens.valueSub (structureClassType n P) (classesOver A)).toDiagram.obj d),
      IsIso u ∧ IsIso v ∧ u ≫ (Local.Sub.restrictMap (frameFieldMap (n := n) P) _ _ hmaps).app d =
        (frameFieldMap (n := n) A).app d ≫ v := by
  let ι := mapPoint (n := n) (inclPoint A) (inclPoint_smul A)
  let hadm := isAdmissible_mapPoint (n := n) (inclPoint A) (inclPoint_smul A)
  let full := Opens.valueSub (structureClassType n A) fun x => classesOver A (ι x)
  let toFull : Opens.fieldBord (structureClassType n A) ⟶ full.toDiagram :=
    Local.Sub.lift (𝟙 _) full fun {_ _} _ p => classesOver_mapPoint A _
  have hfull : IsIso (toFull.app d) := ⟨full.ι.app d, rfl, rfl⟩
  have hZ := Opens.isIso_restrictMap_fieldBordMap ι hadm (classesOver A)
    (isEmbedding_mapPoint_inclPoint A) (isAdmissible_of_mapPoint A)
    fun y hy => mem_range_mapPoint_inclPoint A y hy
  refine ⟨_, toFull.app d ≫ (Local.Sub.restrictMap (Opens.fieldBordMap ι hadm) full _
    (Opens.mapsInto_fieldBordMap ι hadm (classesOver A))).app d,
    isIso_lift_pointOrbitsMap A hA d, inferInstance, ?_⟩
  ext L z
  induction z using Quot.ind with
  | _ z => rfl

include h hA hsec in
/-- **Over a contractible set with a section**, the orbits map to the bordisms with fields of
classes by weak equivalences, at every index. -/
theorem isWeakEquivalence_restrictMap_frameFieldMap_of_contractible (d : Local.Index n) :
    IsWeakEquivalence ((Local.Sub.restrictMap (frameFieldMap (n := n) P)
      (pointOrbitsOver π (extSub S)) (Opens.valueSub (structureClassType n P) (classesOver A))
      hmaps).app d) := by
  obtain ⟨s, hs, hsπ⟩ := hsec
  obtain ⟨p₀, φ, L, hφ, h₁, hL, hL₀, hL₁⟩ := exists_retraction_of_contractible A h hA hs hsπ
  obtain ⟨u, v, hu, hv, e⟩ := exists_isIso_comp_frameFieldMap A hA hmaps d
  refine (isWeakEquivalence_of_isIso u).of_comp_left ?_
  rw [e]
  exact (isWeakEquivalence_frameFieldMap_of_retraction φ hφ h₁ L hL hL₀ hL₁ d).comp
    (isWeakEquivalence_of_isIso v)

include h hA hsec in
/-- Over a contractible set with a section the map from the orbits to the bordisms with classes is
local. -/
theorem isLocal_restrictMap_frameFieldMap_of_contractible :
    Local.IsLocal (Local.Sub.restrictMap (frameFieldMap (n := n) P)
      (pointOrbitsOver π (extSub S)) (Opens.valueSub (structureClassType n P) (classesOver A))
      hmaps) :=
  Local.isLocal_of_levelwise
    (isWeakEquivalence_restrictMap_frameFieldMap_of_contractible A h hA hsec hmaps)

end CobordismLow
