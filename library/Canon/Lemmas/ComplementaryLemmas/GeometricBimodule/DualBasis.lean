import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Epi

/-!
# Bimodules with a dual basis

A graded bimodule over the arc rings with a finite dual basis of homogeneous elements, as a left
module, is projective as a graded left module.  Dual bases are carried along isomorphisms, direct
sums and shifts.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- A finite dual basis of a graded bimodule as a left module: homogeneous elements, and
coefficients which are linear over the ring on the left and respect the degrees. -/
structure DualBasis (M : Khovanov.ArcBimodule m n) where
  /-- The indices. -/
  ι : Type
  /-- They are finite in number. -/
  [fintype : Fintype ι]
  /-- The degree of each element. -/
  degree : ι → ℤ
  /-- The elements. -/
  elt : ι → M.carrier
  /-- The coefficients. -/
  coeff : ι → M.carrier →ₗ[ℤ] Khovanov.ArcRing m
  elt_mem : ∀ i, elt i ∈ M.grading (degree i)
  coeff_mem : ∀ i j v, v ∈ M.grading j → coeff i v ∈ Khovanov.arcRingGrading m (j - degree i)
  coeff_act : ∀ i x v,
    coeff i (M.actLeft x v) = _root_.ArcAlgebra.mul (Khovanov.comul ℤ) x (coeff i v)
  sum_eq : ∀ v, ∑ i, M.actLeft (coeff i v) (elt i) = v

namespace DualBasis

variable {M N : Khovanov.ArcBimodule m n}

/-- The indices are finite in number. -/
instance (b : DualBasis M) : Fintype b.ι := b.fintype

/-- With a dual basis, the left module is projective. -/
theorem projective (b : DualBasis M) (h : Module.Finite ℤ M.carrier) :
    Projective (toModule M h) where
  factors {E X} f e _ := by
    choose a ha using fun i => surjective_of_epi e (f.1 (b.elt i))
    let c : b.ι → E.carrier := fun i => part (ofModule E) (b.degree i) (a i)
    have hc : ∀ i, e.1 (c i) = f.1 (b.elt i) := fun i =>
      (map_part (ofModuleMap e) (b.degree i) (a i)).symm.trans
        ((congrArg (part (ofModule X) (b.degree i)) (ha i)).trans
          (part_self (f.2.2 (b.degree i) _ (b.elt_mem i))))
    have hcm : ∀ i, c i ∈ E.grading (b.degree i) := fun i =>
      part_mem (M := ofModule E) (b.degree i) (a i)
    let g : M.carrier →ₗ[ℤ] E.carrier := ∑ i, (E.act.flip (c i)).comp (b.coeff i)
    have hg : ∀ v, g v = ∑ i, E.act (b.coeff i v) (c i) := fun v => LinearMap.sum_apply _ _ _
    have hgx : ∀ x v, g (M.actLeft x v) = E.act x (g v) := fun x v => by
      rw [hg, hg, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [b.coeff_act, E.act_mul]
    have hgj : ∀ j v, v ∈ M.grading j → g v ∈ E.grading j := fun j v hv => by
      rw [hg]
      refine sum_mem fun i _ => ?_
      have h := E.act_mem _ _ _ _ (b.coeff_mem i j v hv) (hcm i)
      rwa [sub_add_cancel] at h
    have hge : ∀ v : M.carrier, e.1 (g v) = f.1 v := fun v => by
      rw [hg, map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        ((map_sum f.1 _ _).symm.trans (congrArg f.1 (b.sum_eq v)))
      exact (e.2.1 _ _).trans ((congrArg (X.act (b.coeff i v)) (hc i)).trans (f.2.1 _ _).symm)
    exact ⟨⟨g, hgx, hgj⟩, Subtype.ext (LinearMap.ext hge)⟩

/-- A dual basis is carried along an isomorphism. -/
def ofIso (e : M ≅ N) (b : DualBasis M) : DualBasis N where
  ι := b.ι
  fintype := b.fintype
  degree := b.degree
  elt i := e.hom.1 (b.elt i)
  coeff i := (b.coeff i).comp e.inv.1
  elt_mem i := e.hom.2.2.2 _ _ (b.elt_mem i)
  coeff_mem i j v hv := b.coeff_mem i j _ (e.inv.2.2.2 j v hv)
  coeff_act i x v := (congrArg (b.coeff i) (e.inv.2.1 x v)).trans (b.coeff_act i x _)
  sum_eq v := by
    refine (Finset.sum_congr rfl fun i _ => (e.hom.2.1 _ _).symm).trans
      ((map_sum e.hom.1 _ _).symm.trans ((congrArg e.hom.1 (b.sum_eq (e.inv.1 v))).trans ?_))
    exact congrArg (fun f => f.1 v) e.inv_hom_id

/-- The zero bimodule has the empty dual basis. -/
def zero : DualBasis (Khovanov.ArcBimodule.zero m n) where
  ι := Empty
  fintype := inferInstance
  degree := Empty.elim
  elt := Empty.elim
  coeff := Empty.elim
  elt_mem i := i.elim
  coeff_mem i := i.elim
  coeff_act i := i.elim
  sum_eq _ := rfl

/-- The dual basis of a direct sum. -/
def prod (b : DualBasis M) (c : DualBasis N) : DualBasis (M.prod N) where
  ι := b.ι ⊕ c.ι
  fintype := inferInstance
  degree := Sum.elim b.degree c.degree
  elt := Sum.elim (fun i => (b.elt i, 0)) fun i => (0, c.elt i)
  coeff := Sum.elim (fun i => (b.coeff i).comp (LinearMap.fst ℤ M.carrier N.carrier))
    fun i => (c.coeff i).comp (LinearMap.snd ℤ M.carrier N.carrier)
  elt_mem := by
    rintro (i | i)
    · exact Submodule.mem_prod.2 ⟨b.elt_mem i, zero_mem _⟩
    · exact Submodule.mem_prod.2 ⟨zero_mem _, c.elt_mem i⟩
  coeff_mem := by
    rintro (i | i) j v hv
    · exact b.coeff_mem i j _ (Submodule.mem_prod.1 hv).1
    · exact c.coeff_mem i j _ (Submodule.mem_prod.1 hv).2
  coeff_act := by
    rintro (i | i) x v
    · exact b.coeff_act i x v.1
    · exact c.coeff_act i x v.2
  sum_eq v := by
    refine (Fintype.sum_sum_type _).trans (Eq.trans (congrArg₂ (· + ·)
      (x' := LinearMap.inl ℤ M.carrier N.carrier v.1)
      (y' := LinearMap.inr ℤ M.carrier N.carrier v.2) ?_ ?_)
      (Prod.ext (add_zero v.1) (zero_add v.2)))
    · refine Eq.trans ?_ ((map_sum (LinearMap.inl ℤ M.carrier N.carrier) _ _).symm.trans
        (congrArg (LinearMap.inl ℤ M.carrier N.carrier) (b.sum_eq v.1)))
      exact Finset.sum_congr rfl fun i _ => Prod.ext rfl (map_zero (N.actLeft (b.coeff i v.1)))
    · refine Eq.trans ?_ ((map_sum (LinearMap.inr ℤ M.carrier N.carrier) _ _).symm.trans
        (congrArg (LinearMap.inr ℤ M.carrier N.carrier) (c.sum_eq v.2)))
      exact Finset.sum_congr rfl fun i _ => Prod.ext (map_zero (M.actLeft (c.coeff i v.2))) rfl

/-- The dual basis of a shifted bimodule. -/
def shift (s : ℤ) (b : DualBasis M) : DualBasis ((Khovanov.ArcBimodule.shift s).obj M) where
  ι := b.ι
  fintype := b.fintype
  degree i := b.degree i + s
  elt := b.elt
  coeff := b.coeff
  elt_mem i := by
    show b.elt i ∈ M.grading (b.degree i + s - s)
    rw [add_sub_cancel_right]
    exact b.elt_mem i
  coeff_mem i j v hv := by
    rw [show j - (b.degree i + s) = j - s - b.degree i by ring]
    exact b.coeff_mem i _ v hv
  coeff_act := b.coeff_act
  sum_eq := b.sum_eq

end DualBasis

end ComplementaryLemmas.GeometricBimodule
