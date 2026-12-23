/-
The surfaces in the cylinder modulo the local relations are the abstract ones.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Reduction
import Canon.Lemmas.BarNatan.Proofs.AbstractHandle
import Canon.Lemmas.BarNatan.Proofs.DottedDiscs

/-!
# Embedded and abstract cobordisms modulo the local relations

The functor that forgets how the surfaces lie in the cylinder is full and faithful modulo the local
relations, if the smoothings have ends.  Two smoothings without circles are enough to see this.  The
discs with dots and handles span the morphisms between them, and the functor sends these discs to a
basis.

## Main results

* `BarNatan.DiskCob3l.forget_map_handleAt`: what becomes of a handle on a strand.
* `BarNatan.DiskCob3l.bijective_forget_map`: the functor is bijective on all morphisms.
-/

open Set Metric Topology CategoryTheory

noncomputable section

/-- An additive map is bijective if it maps a generating family to a basis. -/
theorem Module.Basis.bijective_of_closure_eq_top {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (b : Module.Basis ι ℤ N) (f : M →+ N) {y : ι → M} (hy : ∀ i, f (y i) = b i)
    (h : AddSubgroup.closure (range y) = ⊤) : Function.Bijective f := by
  let g : N →ₗ[ℤ] M := b.constr ℤ y
  have h1 : f.toIntLinearMap ∘ₗ g = LinearMap.id := b.ext fun i => by
    rw [LinearMap.comp_apply, b.constr_basis, LinearMap.id_apply]
    exact hy i
  have h2 : ∀ x, f (g x) = x := LinearMap.congr_fun h1
  have h3 : Function.Surjective g := fun x => by
    have hx : x ∈ AddSubgroup.closure (range y) := h ▸ trivial
    refine (AddSubgroup.closure_le (g.toAddMonoidHom.range)).2 ?_ hx
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, b.constr_basis ℤ y i⟩
  refine ⟨fun x x' e => ?_, fun x => ⟨g x, h2 x⟩⟩
  obtain ⟨x, rfl⟩ := h3 x
  obtain ⟨x', rfl⟩ := h3 x'
  rw [h2, h2] at e
  rw [e]

namespace BarNatan

/-- One disc gathers nothing. -/
theorem Cobordism.gather_singleton {k : ℕ} {O O' : Smoothing k} (c : BoundaryCircle O O') :
    gather {c} 0 = gather ∅ 0 := by
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [gather_rel, gather_rel]
    simp only [Finset.mem_singleton, Finset.notMem_empty, false_and, or_false]
    exact or_iff_left_of_imp fun h => h.1.trans h.2.symm
  · rw [gather_genus, gather_genus, ite_self, ite_self]

/-- A strand begins with a segment. -/
theorem DiskCob3.eventually_smul_mem {B : Set ℂ} (S : DiskCob3 B) {b : ℂ} (hb : b ∈ B) :
    ∀ᶠ s : ℝ in 𝓝[<] 1, s • b ∈ connectedComponentIn S.curve b ∩ ball 0 1 := by
  obtain ⟨r, hr, h⟩ := exists_ray S hb
  have h1 : ∀ s ∈ Ioc r 1, s • b ∈ S.curve := fun s hs => by
    rcases hs.2.lt_or_eq with hs' | rfl
    exacts [(h s ⟨hs.1, hs'⟩).1, (one_smul ℝ b).symm ▸ mem_curve S hb]
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  refine ⟨?_, (h s hs).2⟩
  have h2 : _root_.IsPreconnected ((fun t : ℝ => t • b) '' Ioc r 1) :=
    isPreconnected_Ioc.image _ (by fun_prop)
  exact h2.subset_connectedComponentIn ⟨1, ⟨hr, le_rfl⟩, one_smul ℝ b⟩ (image_subset_iff.2 h1)
    ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩

namespace DiskCob3l

open Cobordism (circleOf)
open DiskCob3 (boundaryPoint eventually_smul_mem mem_curve)

variable {k : ℕ} {S T : DiskCob3 (circlePoints k)}

/-- **A handle on a strand** becomes a handle on the disc over this strand. -/
theorem forget_map_handleAt (hT : T.IsCircleFree) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {j : Fin k}
    (hj : z ∈ connectedComponentIn T.curve (boundaryPoint k j)) :
    (forget k).map (handleAt T z) = Cob3l.tube (O := T.type) (Sum.inl j) (Sum.inl j) := by
  obtain ⟨g, rfl, hg, -, hgT⟩ := DiskCob3.exists_window T hz Filter.univ_mem
  have hgs : DiskCob3.IsStrand T g :=
    ⟨hg.trans inter_subset_right, hgT (connectedComponentIn_subset _ _ hj)⟩
  obtain ⟨T', D, h, hD⟩ := hgs.exists_addsDisc
  rw [← split_comp_merge_eq_handleAt h hgs hD (mem_ball_self one_pos) rfl]
  exact forget_map_split_comp_merge h hgs hD hT hj

theorem forget_map_handle (hT : T.IsCircleFree) (m : Fin k) :
    (forget k).map (handle (boundaryPoint_mem m) T) =
      Cob3l.tube (O := T.type) (Sum.inl m) (Sum.inl m) := by
  obtain ⟨s, h1, h2⟩ := ((eventually_handleAt (boundaryPoint_mem m) T).and
    (eventually_smul_mem T (boundaryPoint_mem m))).exists
  rw [← h1, forget_map_handleAt hT h2.2 h2.1]

theorem forget_map_dotAt (hT : T.IsCircleFree) (m j : Fin k) :
    (forget k).map (dotAt (boundaryPoint_mem m) T (boundaryPoint k j)) =
      Cob3l.dot (O := T.type) (Sum.inl m) (Sum.inl j) := by
  obtain ⟨s, h1, h2⟩ := (eventually_smul_mem T (boundaryPoint_mem j)).exists
  have h3 := handleAt_eq (boundaryPoint_mem m) (connectedComponentIn_subset _ _ h1) h2
  rw [dotAt_eq_of_isPreconnected _ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) h1
    (mem_connectedComponentIn (mem_curve T (boundaryPoint_mem j)))] at h3
  have h4 := congrArg (forget k).map h3
  rw [forget_map_handleAt hT h2 h1, Functor.map_add, forget_map_handle hT, Functor.map_nsmul,
    Cob3l.tube_eq (Sum.inl m), add_comm, ← two_nsmul] at h4
  have h5 := (Cob3l.dottedBasis (O := T.type) (O' := T.type) (circleOf (Sum.inl m))).isTorsionFree
  have := Module.isTorsionFree_int_iff_isAddTorsionFree.1 h5
  have h6 : ∀ {x y z : Cob3l.of T.type ⟶ Cob3l.of T.type}, x + 2 • y = x + 2 • z → y = z :=
    fun h => nsmul_right_injective two_ne_zero (add_left_cancel h)
  exact (h6 h4).symm

theorem bijective_forget_map_of_isCircleFree [NeZero k] (hSc : S.IsCircleFree)
    (hTc : T.IsCircleFree) :
    Function.Bijective ((forget k).map : ((proj _).obj S ⟶ (proj _).obj T) → _) := by
  let m : Fin k := 0
  have hS := DiskCob3.isReading_type S
  have hT := DiskCob3.isReading_type T
  have := hSc.isEmpty_loop hS
  have := hTc.isEmpty_loop hT
  obtain ⟨y, hy0, hyh, hyd, hy⟩ := exists_closure_eq_top m hSc hS hT
  let f : ((proj _).obj S ⟶ (proj _).obj T) →+ (Cob3l.of S.type ⟶ Cob3l.of T.type) :=
    (forget k).mapAddHom
  let g : ((proj _).obj T ⟶ (proj _).obj T) → (Cob3l.of T.type ⟶ Cob3l.of T.type) :=
    (forget k).map
  have hf : ∀ x a, f (x ≫ a) = f x ≫ g a := (forget k).map_comp
  have hg : g (handle (boundaryPoint_mem m) T) = Cob3l.tube (Sum.inl m) (Sum.inl m) :=
    forget_map_handle hTc m
  have hg' : ∀ i, g (dotAt (boundaryPoint_mem m) T (boundaryPoint k i)) =
      Cob3l.dot (Sum.inl m) (Sum.inl i) := forget_map_dotAt hTc m
  let p : Port S.type T.type := Sum.inl m
  have hfh : ∀ s n, f (y s n) = Cob3l.dotted (circleOf p) s n →
      f (y s (n + 1)) = Cob3l.dotted (circleOf p) s (n + 1) := fun s n h => by
    rw [hyh, hf, h, hg]
    exact Cob3l.dotted_comp_handle (Sum.inl m) s n
  have hfy : ∀ s, circleOf p ∉ s → ∀ n, f (y s n) = Cob3l.dotted (circleOf p) s n := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro _ n
      induction n with
      | zero =>
        rw [hy0, Cob3l.dotted_empty, Cobordism.gather_singleton]
        obtain ⟨C, hC, h⟩ := DiskCob3.exists_isDiscs S.finite S T
        rw [← (DiskCob3.homMk_eq_discs S.finite hC).2 h, ← h.underlying_eq hS hT hC]
        exact forget_map_homMk hC
      | succ n ih => exact hfh _ _ ih
    | insert a s ha ih =>
      obtain ⟨i | l | l, rfl⟩ := Quotient.exists_rep a
      · intro hs n
        obtain ⟨hs1, hs2⟩ := not_or.1 (Finset.mem_insert.not.1 hs)
        refine (congrArg f (hyd s n i ha)).trans ?_
        rw [hf, ih hs2 n, hg']
        exact Cob3l.dotted_comp_dot (m := Sum.inl m) (p := Sum.inl i) ha (fun h => hs1 h.symm) n
      · exact isEmptyElim l
      · exact isEmptyElim l
  refine (Cob3l.dottedBasis (circleOf p)).bijective_of_closure_eq_top f (fun q => ?_) hy
  rw [Cob3l.dottedBasis_apply]
  exact hfy _ q.1.2 q.2

/-- **Surfaces in the cylinder modulo the local relations are determined by the abstract surfaces**,
and all abstract surfaces occur, if the smoothings have ends. -/
theorem bijective_forget_map [NeZero k] (S T : DiskCob3 (circlePoints k)) :
    Function.Bijective ((forget k).map : ((proj _).obj S ⟶ (proj _).obj T) → _) :=
  bijective_map (forget k) ⟨_, boundaryPoint_mem 0⟩
    (fun _ _ hS hT => bijective_forget_map_of_isCircleFree hS hT) S T

instance [NeZero k] : (forget k).Full where
  map_surjective {X Y} := (bijective_forget_map X.as Y.as).2

instance [NeZero k] : (forget k).Faithful where
  map_injective {X Y} _ _ h := (bijective_forget_map X.as Y.as).1 h

end DiskCob3l

end BarNatan

end
