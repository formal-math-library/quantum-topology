import Canon.Cluster.FieldSeed

/-!
# The cluster of a seed in a field of rational functions

The two parts into which the elements of a seed of Berenstein and Zelevinsky's account of cluster
algebras of geometric type fall: the cluster, made of the elements with an exchangeable label,
and the elements that are left over.

## Main definitions

* `Cluster.SkewSymmetrizableSeed.cluster`: the cluster of a seed.
* `Cluster.SkewSymmetrizableSeed.coefficients`: the elements of a seed outside its cluster.
-/

namespace Cluster

namespace SkewSymmetrizableSeed

variable {F : Type*} {m : ℕ}

/-- A relabelling carries the elements with a label in `ex` to the elements with a label in
`ex'`. -/
theorem IsRelabelling.image_eq {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (h : IsRelabelling σ x ex B x' ex' B') :
    x '' (ex : Set (Fin m)) = x' '' (ex' : Set (Fin m)) := by
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨σ i, (h.2.1 i).2 hi, h.1 i⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨σ.symm j, (h.2.1 (σ.symm j)).1 (by simpa using hj), ?_⟩
    rw [← h.1 (σ.symm j), Equiv.apply_symm_apply]

/-- A relabelling carries the elements with a label outside `ex` to the elements with a label
outside `ex'`. -/
theorem IsRelabelling.image_compl_eq {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (h : IsRelabelling σ x ex B x' ex' B') :
    x '' (ex : Set (Fin m))ᶜ = x' '' (ex' : Set (Fin m))ᶜ := by
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨σ i, fun hi' => hi ((h.2.1 i).1 hi'), h.1 i⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨σ.symm j, fun hj' => hj (by simpa using (h.2.1 (σ.symm j)).2 hj'), ?_⟩
    rw [← h.1 (σ.symm j), Equiv.apply_symm_apply]

variable [Field F] [Algebra ℚ F] {n : ℕ}

/-- The **cluster** of a seed: the set of the elements of the seed whose label is exchangeable.
For the seed given by a family `x = (x₁, …, x_m)` and a matrix with columns labelled by the set
`ex` of the exchangeable labels, it is the set `{x_j : j ∈ ex}`; a relabelling of the seed does
not change it.

See more: berenstein-zelevinsky-quantum-cluster p.4
See more: berenstein-zelevinsky-quantum-cluster p.3
See more: berenstein-zelevinsky-quantum-cluster p.4
Convention: a seed is a class up to relabelling, as in `Cluster.SkewSymmetrizableSeed`, so its cluster is a set of elements of the field without labels; stated for all natural numbers `m` and `n`, zero included. -/
def cluster (S : SkewSymmetrizableSeed F m n) : Set F :=
  Quot.lift (fun p : {p : (Fin m → F) × (Σ ex : Finset (Fin m), Matrix (Fin m) ex ℤ) //
      IsLabelling n p.1 p.2.1 p.2.2} => p.1.1 '' (p.1.2.1 : Set (Fin m)))
    (fun _ _ ⟨_, h⟩ => h.image_eq) S

/-- The **coefficients** of a seed: the set `c` of the elements of the seed that are left over
when its cluster is taken away, that is, of the elements whose label is not exchangeable. For the
seed given by a family `x = (x₁, …, x_m)` and a matrix with columns labelled by the set `ex` of
the exchangeable labels, it is the set `{x_i : i ∉ ex}`; a relabelling of the seed does not
change it.

See more: berenstein-zelevinsky-quantum-cluster p.4
Convention: a seed is a class up to relabelling, as in `Cluster.SkewSymmetrizableSeed`, so the set is one of elements of the field without labels; stated for all natural numbers `m` and `n`, zero included. -/
def coefficients (S : SkewSymmetrizableSeed F m n) : Set F :=
  Quot.lift (fun p : {p : (Fin m → F) × (Σ ex : Finset (Fin m), Matrix (Fin m) ex ℤ) //
      IsLabelling n p.1 p.2.1 p.2.2} => p.1.1 '' (p.1.2.1 : Set (Fin m))ᶜ)
    (fun _ _ ⟨_, h⟩ => h.image_compl_eq) S

end SkewSymmetrizableSeed

end Cluster
