import Canon.AlgebraicTopology.TQFT.Surgery.Frobenius
import Canon.Topology.Category.TopCat.StandardCircle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ComponentLabeling.DiffPermSanity

open Metric

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- Characterisation: the component that `φ` labels `i` is labelled `σ(φ, φ') i` by `φ'`. -/
theorem apply_diffPerm (φ φ' : Fin k ≃ ConnectedComponents X) (i : Fin k) :
    φ' (ComponentLabeling.diffPerm φ φ' i) = φ i := by
  simp [ComponentLabeling.diffPerm]

/-- A labelling does not differ from itself. -/
theorem diffPerm_self (φ : Fin k ≃ ConnectedComponents X) :
    ComponentLabeling.diffPerm φ φ = 1 := by
  ext i
  simp [ComponentLabeling.diffPerm]

/-- Exchanging the two labellings inverts the difference permutation. -/
theorem diffPerm_inv (φ φ' : Fin k ≃ ConnectedComponents X) :
    (ComponentLabeling.diffPerm φ φ')⁻¹ = ComponentLabeling.diffPerm φ' φ := by
  ext i
  simp [ComponentLabeling.diffPerm, Equiv.Perm.inv_def]

/-- Differences compose: going from `φ` to `φ'` and then to `φ''` is going from `φ` to `φ''`. -/
theorem diffPerm_mul_diffPerm (φ φ' φ'' : Fin k ≃ ConnectedComponents X) :
    ComponentLabeling.diffPerm φ' φ'' * ComponentLabeling.diffPerm φ φ' =
      ComponentLabeling.diffPerm φ φ'' := by
  ext i
  simp [ComponentLabeling.diffPerm]

/-- Relabelling by a permutation `σ` differs from the old labelling by `σ`. -/
theorem diffPerm_trans_left (σ : Equiv.Perm (Fin k)) (φ : Fin k ≃ ConnectedComponents X) :
    ComponentLabeling.diffPerm (σ.trans φ) φ = σ := by
  ext i
  simp [ComponentLabeling.diffPerm]

/-- The labellings of a space form a torsor of the permutation group: from a fixed labelling `φ`
every permutation is the difference `σ(φ', φ)` for exactly one labelling `φ'`. -/
theorem existsUnique_diffPerm_eq (φ : Fin k ≃ ConnectedComponents X) (σ : Equiv.Perm (Fin k)) :
    ∃! φ' : Fin k ≃ ConnectedComponents X, ComponentLabeling.diffPerm φ' φ = σ := by
  refine ⟨σ.trans φ, diffPerm_trans_left σ φ, fun ψ hψ => ?_⟩
  ext i
  rw [← hψ]
  simp [ComponentLabeling.diffPerm]

/-- The base point `(1, 0)` of the circle. -/
noncomputable def basePoint : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The circle is connected. -/
instance connectedSpace_circle : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere h 0 zero_le_one)

/-- Two points of the same circle of `S¹ × {1, …, k}` lie in one component. -/
theorem mk_eq_mk (k : ℕ) (i : Fin k) (x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ConnectedComponents.mk ((x, i) : TopCat.standardCircle k) =
      ConnectedComponents.mk ((y, i) : TopCat.standardCircle k) := by
  have hc : IsConnected (Set.range fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((z, i) : TopCat.standardCircle k)) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image _ (Continuous.prodMk_left i).continuousOn
  exact ConnectedComponents.coe_eq_coe'.2
    (hc.isPreconnected.subset_connectedComponent ⟨y, rfl⟩ ⟨x, rfl⟩)

/-- Points of different circles of `S¹ × {1, …, k}` lie in different components. -/
theorem mk_injective (k : ℕ) (i j : Fin k) (x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h : ConnectedComponents.mk ((x, i) : TopCat.standardCircle k) =
      ConnectedComponents.mk ((y, j) : TopCat.standardCircle k)) : i = j := by
  have hs : Continuous fun p : TopCat.standardCircle k => p.2 := continuous_snd
  exact (hs.connectedComponentsLift_apply_coe (x, i)).symm.trans
    ((congrArg hs.connectedComponentsLift h).trans (hs.connectedComponentsLift_apply_coe (y, j)))

/-- The standard labelling of the `k`-component circle `S¹ × {1, …, k}`: the label `i` goes to
the component of the `i`-th circle. -/
noncomputable def standard (k : ℕ) : Fin k ≃ ConnectedComponents (TopCat.standardCircle k) :=
  Equiv.ofBijective (fun i => ConnectedComponents.mk ((basePoint, i) : TopCat.standardCircle k))
    ⟨fun i j h => mk_injective k i j _ _ h, fun c => by
      obtain ⟨⟨x, i⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨i, mk_eq_mk k i _ _⟩⟩

/-- The standard labelling sends `i` to the component of the point `(x, i)`, for any `x`. -/
theorem standard_apply (k : ℕ) (i : Fin k) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    standard k i = ConnectedComponents.mk ((x, i) : TopCat.standardCircle k) :=
  mk_eq_mk k i _ _

/-- Value on the three-component circle: the labelling that renames the standard labels by the
cycle `0 ↦ 1 ↦ 2 ↦ 0` differs from the standard one by that cycle. -/
theorem diffPerm_cycle_standard :
    ComponentLabeling.diffPerm ((finRotate 3).trans (standard 3)) (standard 3) = finRotate 3 :=
  diffPerm_trans_left _ _

/-- Value on the three-component circle, in the other order: the standard labelling differs from
its renaming by the cycle `0 ↦ 1 ↦ 2 ↦ 0` by the inverse cycle, which sends `0` to `2`. -/
theorem diffPerm_standard_cycle_apply_zero :
    ComponentLabeling.diffPerm (standard 3) ((finRotate 3).trans (standard 3)) 0 = 2 := by
  rw [← diffPerm_inv, diffPerm_cycle_standard]
  decide

/-- The order of the two labellings matters. -/
theorem diffPerm_ne_swap :
    ComponentLabeling.diffPerm (standard 3) ((finRotate 3).trans (standard 3)) ≠
      ComponentLabeling.diffPerm ((finRotate 3).trans (standard 3)) (standard 3) := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  simp only [diffPerm_standard_cycle_apply_zero, diffPerm_cycle_standard] at h0
  revert h0
  decide

/-- The labelling that a homeomorphism `f : C_k ≃ₜ X` induces: the label `i` goes to the component
of `X` that contains the image of the `i`-th circle. -/
noncomputable def ofHomeomorph (f : TopCat.standardCircle k ≃ₜ X) : Fin k ≃ ConnectedComponents X :=
  (standard k).trans f.connectedComponentsCongr

/-- The induced labelling sends `i` to the component of `f (x, i)`, for any point `x` of the
circle. -/
theorem ofHomeomorph_apply (f : TopCat.standardCircle k ≃ₜ X) (i : Fin k)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ofHomeomorph f i = ConnectedComponents.mk (f (x, i)) := by
  rw [ofHomeomorph, Equiv.trans_apply, standard_apply k i x]
  exact Topology.IsCoinducing.connectedComponentsHomeomorph_mk _ _ _

/-- The difference permutation of the source: for two homeomorphisms `f, f' : C_k ≃ₜ X`, the
difference permutation of the induced labellings is the permutation of the copies that `f'⁻¹ ∘ f`
induces: `f'⁻¹ ∘ f` carries the `i`-th circle into the circle with label `σ(φ, φ') i`. -/
theorem diffPerm_ofHomeomorph_apply (f f' : TopCat.standardCircle k ≃ₜ X) (i : Fin k)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ComponentLabeling.diffPerm (ofHomeomorph f) (ofHomeomorph f') i = (f'.symm (f (x, i))).2 := by
  rw [ComponentLabeling.diffPerm, Equiv.trans_apply, Equiv.symm_apply_eq,
    ofHomeomorph_apply f i x, ofHomeomorph_apply f' _ (f'.symm (f (x, i))).1]
  exact congrArg ConnectedComponents.mk (f'.apply_symm_apply _).symm

/-- Renaming the copies of `C_k` by a permutation `σ`, as a homeomorphism of `C_k`. -/
noncomputable def permCopies (σ : Equiv.Perm (Fin k)) : TopCat.standardCircle k ≃ₜ TopCat.standardCircle k :=
  (Homeomorph.refl _).prodCongr σ.toHomeomorphOfDiscrete

/-- On `C_k` itself the renaming of the copies by `σ` differs from the identity by `σ`: the
identification of the classes of self-maps of `C_k` with permutations. -/
theorem diffPerm_ofHomeomorph_permCopies (σ : Equiv.Perm (Fin k)) :
    ComponentLabeling.diffPerm (ofHomeomorph (permCopies σ)) (ofHomeomorph (Homeomorph.refl _)) =
      σ := by
  ext i
  rw [diffPerm_ofHomeomorph_apply _ _ i basePoint]
  rfl

/-- Every labelling of a space homeomorphic to `C_k` is induced by a homeomorphism from `C_k`:
precomposing `f` with a renaming of the copies turns its labelling into any other. -/
theorem exists_ofHomeomorph_eq (f : TopCat.standardCircle k ≃ₜ X) (φ : Fin k ≃ ConnectedComponents X) :
    ∃ f' : TopCat.standardCircle k ≃ₜ X, ofHomeomorph f' = φ := by
  refine ⟨(permCopies (ComponentLabeling.diffPerm φ (ofHomeomorph f))).trans f, ?_⟩
  ext i
  rw [ofHomeomorph_apply _ i basePoint]
  change ConnectedComponents.mk (f (basePoint, ComponentLabeling.diffPerm φ (ofHomeomorph f) i)) =
    φ i
  rw [← ofHomeomorph_apply f _ basePoint]
  exact apply_diffPerm φ (ofHomeomorph f) i

end ComponentLabeling.DiffPermSanity

namespace CircleCopiesSanity

open Metric ComponentLabeling.DiffPermSanity

/-- `C_0` is empty. -/
theorem isEmpty_zero : IsEmpty (TopCat.standardCircle 0) :=
  inferInstanceAs (IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin 0))

/-- `C_k` has exactly `k` connected components. -/
theorem card_connectedComponents (k : ℕ) :
    Nat.card (ConnectedComponents (TopCat.standardCircle k)) = k := by
  rw [← Nat.card_congr (standard k), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `C_k` is compact. -/
theorem compactSpace (k : ℕ) : CompactSpace (TopCat.standardCircle k) :=
  inferInstanceAs (CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin k))

/-- `C_k` is a Hausdorff space. -/
theorem t2Space (k : ℕ) : T2Space (TopCat.standardCircle k) :=
  inferInstanceAs (T2Space (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin k))

/-- `C_1` is connected. -/
theorem connectedSpace_one : ConnectedSpace (TopCat.standardCircle 1) :=
  inferInstanceAs (ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin 1))

/-- The `i`-th copy `S¹ × {i}` of the circle is open and closed in `C_k`. -/
theorem isClopen_copy (k : ℕ) (i : Fin k) : IsClopen {p : TopCat.standardCircle k | p.2 = i} :=
  (isClopen_discrete ({i} : Set (Fin k))).preimage continuous_snd

/-- The inclusion `x ↦ (x, i)` of the circle in `C_k` is an embedding, and its image is the `i`-th
copy `S¹ × {i}`. -/
theorem isEmbedding_incl (k : ℕ) (i : Fin k) :
    Topology.IsEmbedding
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => ((x, i) : TopCat.standardCircle k)) ∧
      Set.range (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => ((x, i) : TopCat.standardCircle k)) =
        {p : TopCat.standardCircle k | p.2 = i} :=
  ⟨isEmbedding_prodMkLeft i, Set.ext fun p =>
    ⟨fun ⟨_, hx⟩ => hx ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl (Eq.symm hp)⟩⟩⟩

/-- `C_2` is not connected, so it is not a circle. -/
theorem not_connectedSpace_two : ¬ ConnectedSpace (TopCat.standardCircle 2) := by
  intro h
  have h1 := card_connectedComponents 2
  have hs : Subsingleton (ConnectedComponents (TopCat.standardCircle 2)) := inferInstance
  rw [@Nat.card_of_subsingleton _ (standard 2 0) hs] at h1
  exact absurd h1 (by decide)

/-- The disjoint union of `k` copies of the circle: `C_k` is homeomorphic to it, the point
`(x, i)` going to the point `x` of the `i`-th copy. -/
noncomputable def homeomorphSigma (k : ℕ) :
    TopCat.standardCircle k ≃ₜ (Σ _ : Fin k, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun p := ⟨p.2, p.1⟩
  invFun s := (s.2, s.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_prod_of_discrete_right.2 fun i =>
    continuous_sigmaMk (σ := fun _ : Fin k => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i := i)
  continuous_invFun := continuous_sigma fun i => Continuous.prodMk_left i

/-- The homeomorphism with the disjoint union sends `(x, i)` to the point `x` of the `i`-th
copy. -/
theorem homeomorphSigma_apply (k : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin k) :
    homeomorphSigma k (x, i) = ⟨i, x⟩ :=
  rfl

/-- The circle of `C_k` is the unit circle of the complex plane: `C_1` is homeomorphic to the
group `Circle` of complex numbers of norm one. -/
noncomputable def homeomorphCircle : TopCat.standardCircle 1 ≃ₜ Circle :=
  (Homeomorph.prodUnique (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (Fin 1)).trans
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype
      (p := fun x => x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (q := fun z => z ∈ sphere (0 : ℂ) 1) fun x => by
        rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
        exact (Complex.orthonormalBasisOneI.repr.symm.norm_map x).symm ▸ Iff.rfl)

/-- The homeomorphism of `C_1` with the unit circle of the complex plane sends the point with
coordinates `(a, b)` to the complex number `a + b i`. -/
theorem coe_homeomorphCircle (p : TopCat.standardCircle 1) :
    (homeomorphCircle p : ℂ) = ((p.1 : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) +
      ((p.1 : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply _

end CircleCopiesSanity
