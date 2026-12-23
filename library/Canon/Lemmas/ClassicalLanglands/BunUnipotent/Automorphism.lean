/-
Automorphism groups in a double coset groupoid are built from subgroups of vector groups.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Cospan
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Automorphism groups are unipotent

`HasVectorChain m H` says that the subgroup functor `H` has a chain of length `m` down to `1`,
each step being the kernel of a natural additive map to a vector group, so that the successive
quotients are subgroups of vector groups. The automorphism groups of the objects over `k` have
such a chain along any tower of extensions by vector functors.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

variable {k : Type u} [Field k]

/-- A chain of kernels of natural additive maps to vector groups, ending in the trivial group. -/
def HasVectorChain (G : GroupFunctor k) :
    ℕ → (∀ C : CommAlgCat.{u} k, Subgroup (G.obj C)) → Prop
  | 0, H => ∀ C : CommAlgCat.{u} k, H C = ⊥
  | m + 1, H => ∃ (n : ℕ) (χ : ∀ C : CommAlgCat.{u} k, G.obj C → Fin n → C),
      (∀ C, ∀ p ∈ H C, ∀ q ∈ H C, χ C (p * q) = χ C p + χ C q) ∧
      (∀ {C C' : CommAlgCat.{u} k} (f : C ⟶ C'), ∀ p ∈ H C,
        χ C' (G.map f p) = fun t ↦ f (χ C p t)) ∧
      ∃ K : ∀ C, Subgroup (G.obj C), (∀ C p, p ∈ K C ↔ p ∈ H C ∧ χ C p = 0) ∧
        HasVectorChain G m K

/-- A chain on the image and a chain on the kernel of a homomorphism give a chain. -/
theorem hasVectorChain_of_hom {G G' : GroupFunctor k} (π : G ⟶ G') {m₂ : ℕ} :
    ∀ {m : ℕ} {H : ∀ C, Subgroup (G.obj C)} {H' : ∀ C, Subgroup (G'.obj C)},
      (∀ C, ∀ p ∈ H C, π.app C p ∈ H' C) → HasVectorChain G' m H' →
      HasVectorChain G m₂ (fun C ↦ H C ⊓ (π.app C).hom.ker) → HasVectorChain G (m + m₂) H := by
  intro m
  induction m with
  | zero =>
    intro H H' hH hm hker
    rw [Nat.zero_add]
    convert hker using 1
    funext C
    refine (inf_eq_left.mpr fun p hp ↦ ?_).symm
    simpa [hm C] using hH C p hp
  | succ m ih =>
    intro H H' hH hm hker
    obtain ⟨n, χ, hadd, hnat, K, hK, hKm⟩ := hm
    rw [Nat.succ_add]
    refine ⟨n, fun C p ↦ χ C (π.app C p), fun C p hp q hq ↦ ?_, fun {C C'} f p hp ↦ ?_,
      fun C ↦ H C ⊓ (K C).comap (π.app C).hom, fun C p ↦ ?_, ih (fun C p hp ↦ hp.2) hKm ?_⟩
    · exact (congrArg (χ C) (map_mul (π.app C).hom p q)).trans
        (hadd C _ (hH C p hp) _ (hH C q hq))
    · exact (congrArg (χ C') (app_map π f p)).trans (hnat f _ (hH C p hp))
    · simp only [Subgroup.mem_inf, Subgroup.mem_comap, hK]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hH C p h.1, h.2⟩⟩
    · convert hker using 2 with C
      rw [inf_assoc]
      refine congrArg _ (inf_eq_right.mpr fun p hp ↦ ?_)
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hp]
      exact one_mem _

namespace Cospan

variable (d : Cospan k)

/-- The group functor of pairs acting on the objects. -/
def pairs : GroupFunctor k where
  obj C := GrpCat.of (d.L.obj C × d.R.obj C)
  map f := GrpCat.ofHom (MonoidHom.prodMap (d.L.map f).hom (d.R.map f).hom)
  map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun p ↦
    Prod.ext (map_id_apply d.L p.1) (map_id_apply d.R p.2)
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun p ↦
    Prod.ext (map_map d.L f g p.1).symm (map_map d.R f g p.2).symm

/-- The value over `C` of an object over `k`. -/
def baseChange (g : d.M.obj (CommAlgCat.of k k)) (C : CommAlgCat.{u} k) : d.M.obj C :=
  d.M.map (CommAlgCat.ofHom (Algebra.ofId k C)) g

/-- The automorphisms over `C` of an object over `k`. -/
def autGroup (g : d.M.obj (CommAlgCat.of k k)) (C : CommAlgCat.{u} k) :
    Subgroup (d.pairs.obj C) where
  carrier := {p | d.Carries (d.baseChange g C) (d.baseChange g C) p}
  one_mem' := by
    change d.left.app C 1 * _ = _ * d.right.app C 1
    rw [map_one, map_one, one_mul, mul_one]
  mul_mem' {p q} hp hq := by
    change d.left.app C (p.1 * q.1) * _ = _ * d.right.app C (p.2 * q.2)
    rw [map_mul, map_mul, mul_assoc, show d.left.app C q.1 * _ = _ from hq, ← mul_assoc,
      show d.left.app C p.1 * _ = _ from hp, mul_assoc]
  inv_mem' {p} hp := by
    change d.left.app C p.1⁻¹ * _ = _ * d.right.app C p.2⁻¹
    rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      show d.left.app C p.1 * _ = _ from hp, mul_inv_cancel_right]

/-- Every automorphism group of an object over `k` has a chain of length `m`. -/
def HasUnipotentAut (m : ℕ) : Prop :=
  ∀ g : d.M.obj (CommAlgCat.of k k), HasVectorChain d.pairs m (d.autGroup g)

/-- A cospan of trivial groups has trivial automorphism groups. -/
theorem hasUnipotentAut_of_subsingleton [∀ A, Subsingleton (d.L.obj A)]
    [∀ A, Subsingleton (d.R.obj A)] : d.HasUnipotentAut 0 := fun g C ↦ by
  refine le_antisymm (fun p _ ↦ ?_) bot_le
  exact Subgroup.mem_bot.mpr (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

namespace Extension

variable {d} {d' : Cospan k} {VL VR V : Type u} [AddCommGroup VL] [Module k VL] [AddCommGroup VR]
  [Module k VR] [AddCommGroup V] [Module k V] (E : d.Extension d' VL VR V) {n h : ℕ}

/-- The projection of pairs. -/
def projPairs : d.pairs ⟶ d'.pairs where
  app C := GrpCat.ofHom (MonoidHom.prodMap (E.extL.proj.app C).hom (E.extR.proj.app C).hom)
  naturality _ _ f := GrpCat.hom_ext <| MonoidHom.ext fun p ↦
    Prod.ext (app_map E.extL.proj f p.1) (app_map E.extR.proj f p.2)

/-- Automorphism groups stay unipotent along an extension by vector functors. -/
theorem hasUnipotentAut (S : LinearSolver E.difference n h) {m : ℕ} (H : d'.HasUnipotentAut m) :
    d.HasUnipotentAut (m + 1) := by
  intro g
  have hproj (C : CommAlgCat.{u} k) : E.extM.proj.app C (d.baseChange g C) =
      d'.baseChange (E.extM.proj.app _ g) C := app_map _ _ _
  refine hasVectorChain_of_hom E.projPairs (fun C p hp ↦ ?_) (H (E.extM.proj.app _ g)) ?_
  · have := E.carries_proj hp
    rw [hproj] at this
    exact this
  classical
  have hlift (C : CommAlgCat.{u} k) (p : d.pairs.obj C)
      (hp : p ∈ d.autGroup g C ⊓ (E.projPairs.app C).hom.ker) :
      ∃ u, E.difference.lTensor C u = 0 ∧ E.lift 1 1 u = p := by
    have h := MonoidHom.mem_ker.mp hp.2
    obtain ⟨u, hu⟩ := E.exists_lift (l := 1) (r := 1) (q := p)
      ((congrArg Prod.fst h).trans (map_one _).symm) ((congrArg Prod.snd h).trans (map_one _).symm)
    refine ⟨u, ?_, hu⟩
    have h' : d.Carries (d.baseChange g C) (d.baseChange g C) (E.lift 1 1 u) := by
      rw [hu]; exact hp.1
    have := (E.equation_iff (c := 0) (by
      rw [map_one, map_one, E.extM.incl_zero, one_mul, mul_one, mul_one]) u).mp h'
    rwa [neg_zero] at this
  let χ (C : CommAlgCat.{u} k) (p : d.pairs.obj C) : Fin n → C :=
    if hp : ∃ u, E.lift 1 1 u = p then fun t ↦ coord (S.kerCoord t) hp.choose else 0
  have hχ (C : CommAlgCat.{u} k) (u : C ⊗[k] (VL × VR)) :
      χ C (E.lift 1 1 u) = fun t ↦ coord (S.kerCoord t) u := by
    have hp : ∃ w, E.lift 1 1 w = E.lift 1 1 u := ⟨u, rfl⟩
    simp only [χ, dif_pos hp, E.lift_injective 1 1 hp.choose_spec]
  refine ⟨n, χ, fun C p hp q hq ↦ ?_, fun {C C'} f p hp ↦ ?_, fun _ ↦ ⊥, fun C p ↦ ?_, fun _ ↦ rfl⟩
  · obtain ⟨u, -, rfl⟩ := hlift C p hp
    obtain ⟨w, -, rfl⟩ := hlift C q hq
    have hmul : (E.lift 1 1 u * E.lift 1 1 w : d.pairs.obj C) = E.lift 1 1 (u + w) := by
      refine Prod.ext ?_ ?_
      · simp [lift, fstPart, map_add, VectorExtension.incl_add]
      · simp [lift, sndPart, map_add, VectorExtension.incl_add]
    refine (congrArg (χ C) hmul).trans ?_
    rw [hχ, hχ, hχ]
    funext t
    simp
  · obtain ⟨u, -, rfl⟩ := hlift C p hp
    have hmap : d.pairs.map f (E.lift 1 1 u) = E.lift 1 1 (tensorMap (VL × VR) f u) := by
      change d.mapArrow f _ = _
      rw [E.mapArrow_lift, map_one, map_one]
    rw [hmap, hχ, hχ]
    funext t
    rw [coord_tensorMap]
  · have hone : E.lift 1 1 (0 : C ⊗[k] (VL × VR)) = (1 : d.pairs.obj C) := by
      refine Prod.ext ?_ ?_ <;>
        simp [lift, fstPart, sndPart, VectorExtension.incl_zero] <;> rfl
    rw [Subgroup.mem_bot]
    constructor
    · rintro rfl
      refine ⟨one_mem _, ?_⟩
      rw [← hone, hχ]
      funext t
      simp
    · rintro ⟨hp, h0⟩
      obtain ⟨u, hu, rfl⟩ := hlift C p hp
      rw [hχ] at h0
      have hu' := S.eq_solution hu
      rw [h0, LinearSolver.solution] at hu'
      simp [combine] at hu'
      rw [hu', hone]

end Extension

end Cospan

end BunUnipotent
