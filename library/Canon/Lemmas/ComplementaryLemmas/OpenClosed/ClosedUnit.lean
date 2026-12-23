/-
The disc gives the unit of the product of the pants.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.LinearTheory
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Cylinder
import Canon.Lemmas.OpenClosedTFT.PlanarUnion

/-!
# The disc is the unit

In a theory that takes disjoint unions to tensor products, the vector of the disc with one
outgoing circle is the unit of the product of the pants: the pants with one hole filled by a disc
and the other one by a cylinder is a cylinder.

## Main results

* `ComplementaryLemmas.DiscHoles.isEnumeration_union`: the string boundaries of the disjoint union of two
  discs with holes.
* `ComplementaryLemmas.DiscHoles.map_union_tprod`: the map of a disjoint union on pure tensors.
* `ComplementaryLemmas.DiscHoles.map_disc_mul`: the disc is the unit.
-/

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

noncomputable section

namespace ComplementaryLemmas.DiscHoles

universe w

/-- The pieces of the first surface in a disjoint union. -/
theorem piece_castAdd {L : Type w} (S₁ S₂ : OpenClosedBorderedSurface.{0} L) (k : Fin S₁.n) :
    (disjointUnion S₁ S₂).piece (Fin.castAdd S₂.n k) = (S₁.piece k).map Sum.inl := by
  simp [disjointUnion, unionPiece]

/-- The pieces of the second surface in a disjoint union. -/
theorem piece_natAdd {L : Type w} (S₁ S₂ : OpenClosedBorderedSurface.{0} L) (k : Fin S₂.n) :
    (disjointUnion S₁ S₂).piece (Fin.natAdd S₁.n k) = (S₂.piece k).map Sum.inr := by
  simp [disjointUnion, unionPiece]

variable {p q : ℕ} (E : DiscHoles p) (F : DiscHoles q) (L : Type w)

/-- The string boundaries of the disjoint union of two discs with holes. -/
theorem isEnumeration_union :
    IsEnumeration (disjointUnion (E.surface L) (F.surface L)) (fun _ : Fin (p + q) => none)
      (fun _ : Fin (1 + 1) => none) (unionList (E.inc L) (F.inc L))
      (unionList (E.out L) (F.out L)) := by
  obtain ⟨ei, eo, es, et, ej, ek⟩ := E.isEnumeration_surface L
  obtain ⟨fi, fo, fs, ft, fj, fk⟩ := F.isEnumeration_surface L
  have hE : ∀ {ε s} {k : Fin (p + 1)}, IsString (disjointUnion (E.surface L) (F.surface L)) ε s
      (Fin.castAdd (q + 1) k) → IsString (E.surface L) ε none k := fun {ε s k} h =>
    (E.isString_surface_iff L ε none k).2 ⟨(congrArg (HasDirection _ ε)
      (piece_castAdd (E.surface L) (F.surface L) k)).mp h.2.1, rfl⟩
  have hF : ∀ {ε s} {k : Fin (q + 1)}, IsString (disjointUnion (E.surface L) (F.surface L)) ε s
      (Fin.natAdd (p + 1) k) → IsString (F.surface L) ε none k := fun {ε s k} h =>
    (F.isString_surface_iff L ε none k).2 ⟨(congrArg (HasDirection _ ε)
      (piece_natAdd (E.surface L) (F.surface L) k)).mp h.2.1, rfl⟩
  refine ⟨injective_unionList ei fi, injective_unionList eo fo, fun i => ?_, fun i => ?_,
    fun k s hk => ?_, fun k s hk => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [unionList, Fin.append_left]
      exact isString_disjointUnion_left (S₂ := F.surface L) (es i)
    | right i =>
      rw [unionList, Fin.append_right]
      exact isString_disjointUnion_right (S₁ := E.surface L) (fs i)
  · induction i using Fin.addCases with
    | left i =>
      rw [unionList, Fin.append_left]
      exact isString_disjointUnion_left (S₂ := F.surface L) (et i)
    | right i =>
      rw [unionList, Fin.append_right]
      exact isString_disjointUnion_right (S₁ := E.surface L) (ft i)
  · change Fin (p + 1 + (q + 1)) at k
    induction k using Fin.addCases with
    | left k => exact mem_range_unionList_left (ej k none (hE hk))
    | right k => exact mem_range_unionList_right (fj k none (hF hk))
  · change Fin (p + 1 + (q + 1)) at k
    induction k using Fin.addCases with
    | left k => exact mem_range_unionList_left (ek k none (hE hk))
    | right k => exact mem_range_unionList_right (fk k none (hF hk))

/-! ### Theories -/

section Theory

variable {L : Type w} {k : Type} [Field k]

/-- The canonical isomorphism of the tensor products over two lists, on pure tensors. -/
theorem join_tprod {m₁ m₂ : ℕ} (N : Fin m₁ ⊕ Fin m₂ → Type) [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] (x₁ : ∀ i, N (Sum.inl i)) (x₂ : ∀ i, N (Sum.inr i)) :
    PiTensorProduct.reindex k N finSumFinEquiv
      (PiTensorProduct.tmulEquivDep k N ((⨂ₜ[k] i, x₁ i) ⊗ₜ[k] (⨂ₜ[k] i, x₂ i))) =
      ⨂ₜ[k] i, (Sum.rec x₁ x₂ (finSumFinEquiv.symm i) : N (finSumFinEquiv.symm i)) := by
  rw [PiTensorProduct.tmulEquivDep_apply, PiTensorProduct.reindex_tprod]

variable (T : OpenClosedLinearTFT.{0} k L) {S S₁ S₂ : OpenClosedBorderedSurface.{0} L}
  {m n m₁ n₁ m₂ n₂ : ℕ} {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n}
  {inc₂ : Fin m₂ → Fin S₂.n} {out₂ : Fin n₂ → Fin S₂.n} {inc : Fin (m₁ + m₂) → Fin S.n}
  {out : Fin (n₁ + n₂) → Fin S.n}

/-- The map of a disjoint union of surfaces on pure tensors. -/
theorem map_union_tprod {a₁ : Fin m₁ → Option (L × L)} {b₁ : Fin n₁ → Option (L × L)}
    {a₂ : Fin m₂ → Option (L × L)} {b₂ : Fin n₂ → Option (L × L)}
    (h₁ : IsEnumeration S₁ a₁ b₁ inc₁ out₁) (h₂ : IsEnumeration S₂ a₂ b₂ inc₂ out₂)
    (h : IsEnumeration S (fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i))
      (fun j => Sum.elim b₁ b₂ (finSumFinEquiv.symm j)) inc out)
    (hu : IsFreeUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) {x₁ : ∀ i, T.H (a₁ i)}
    {x₂ : ∀ i, T.H (a₂ i)} {y₁ : ∀ j, T.H (b₁ j)} {y₂ : ∀ j, T.H (b₂ j)}
    (e₁ : T.map S₁ h₁ (⨂ₜ[k] i, x₁ i) = ⨂ₜ[k] j, y₁ j)
    (e₂ : T.map S₂ h₂ (⨂ₜ[k] i, x₂ i) = ⨂ₜ[k] j, y₂ j) :
    T.map S h (⨂ₜ[k] i, (Sum.rec x₁ x₂ (finSumFinEquiv.symm i) :
        T.H (Sum.elim a₁ a₂ (finSumFinEquiv.symm i)))) =
      ⨂ₜ[k] j, (Sum.rec y₁ y₂ (finSumFinEquiv.symm j) :
        T.H (Sum.elim b₁ b₂ (finSumFinEquiv.symm j))) := by
  have h3 : TensorProduct.map (T.map S₁ h₁) (T.map S₂ h₂)
      ((⨂ₜ[k] i, x₁ i) ⊗ₜ[k] (⨂ₜ[k] i, x₂ i)) = (⨂ₜ[k] j, y₁ j) ⊗ₜ[k] (⨂ₜ[k] j, y₂ j) := by
    rw [TensorProduct.map_tmul, e₁, e₂]
  have h4 := congrArg (fun v : (⨂[k] j, T.H (b₁ j)) ⊗[k] (⨂[k] j, T.H (b₂ j)) =>
    PiTensorProduct.reindex k (fun j => T.H (Sum.elim b₁ b₂ j)) finSumFinEquiv
      (PiTensorProduct.tmulEquivDep k (fun j => T.H (Sum.elim b₁ b₂ j)) v)) h3
  have h5 := join_tprod (k := k) (fun i => T.H (Sum.elim a₁ a₂ i)) x₁ x₂
  have h6 := h4.trans (join_tprod (k := k) (fun j => T.H (Sum.elim b₁ b₂ j)) y₁ y₂)
  have h7 := (LinearMap.congr_fun (T.map_union h₁ h₂ h hu)
    ((⨂ₜ[k] i, x₁ i) ⊗ₜ[k] (⨂ₜ[k] i, x₂ i))).trans h6
  exact (congrArg (T.map S h) h5.symm).trans h7

/-- Equal lists of sectors give the same map. -/
theorem map_tprod_congr {a a' : Fin m → Option (L × L)} {b b' : Fin n → Option (L × L)}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} (ha : a = a') (hb : b = b')
    (h : IsEnumeration S a b inc out) (h' : IsEnumeration S a' b' inc out)
    {x : ∀ i, T.H (a i)} {x' : ∀ i, T.H (a' i)} {y : ∀ i, T.H (b i)} {y' : ∀ i, T.H (b' i)}
    (hx : x ≍ x') (hy : y ≍ y') (e : T.map S h (⨂ₜ[k] i, x i) = ⨂ₜ[k] j, y j) :
    T.map S h' (⨂ₜ[k] i, x' i) = ⨂ₜ[k] j, y' j := by
  subst ha hb
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  exact e

/-- The sectors of two joined lists of circles. -/
theorem elim_none_eq (m₁ m₂ : ℕ) : (fun i : Fin (m₁ + m₂) => Sum.elim
    (fun _ : Fin m₁ => (none : Option (L × L))) (fun _ : Fin m₂ => none)
      (finSumFinEquiv.symm i)) = fun _ => none := by
  funext i
  induction i using Fin.addCases with
  | left i => rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  | right i => rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Two joined lists of states of circles. -/
theorem rec_heq_append (x₁ : Fin m₁ → T.H none) (x₂ : Fin m₂ → T.H none) :
    (fun i : Fin (m₁ + m₂) => (Sum.rec x₁ x₂ (finSumFinEquiv.symm i) : T.H (Sum.elim
      (fun _ : Fin m₁ => (none : Option (L × L))) (fun _ : Fin m₂ => none)
        (finSumFinEquiv.symm i)))) ≍ Fin.append x₁ x₂ := by
  refine Function.hfunext rfl fun i j hij => ?_
  obtain rfl := eq_of_heq hij
  induction i using Fin.addCases with
  | left i => rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]; exact HEq.rfl
  | right i => rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]; exact HEq.rfl

/-- The map of a disjoint union of surfaces with closed strings, on pure tensors. -/
theorem map_union_append (h₁ : IsEnumeration S₁ (fun _ => none) (fun _ => none) inc₁ out₁)
    (h₂ : IsEnumeration S₂ (fun _ => none) (fun _ => none) inc₂ out₂)
    (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out)
    (hu : IsFreeUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) {x₁ : Fin m₁ → T.H none}
    {x₂ : Fin m₂ → T.H none} {y₁ : Fin n₁ → T.H none} {y₂ : Fin n₂ → T.H none}
    (e₁ : T.map S₁ h₁ (⨂ₜ[k] i, x₁ i) = ⨂ₜ[k] j, y₁ j)
    (e₂ : T.map S₂ h₂ (⨂ₜ[k] i, x₂ i) = ⨂ₜ[k] j, y₂ j) :
    T.map S h (⨂ₜ[k] i, Fin.append x₁ x₂ i) = ⨂ₜ[k] j, Fin.append y₁ y₂ j := by
  have h' : IsEnumeration S
      (fun i => Sum.elim (fun _ : Fin m₁ => none) (fun _ : Fin m₂ => none) (finSumFinEquiv.symm i))
      (fun i => Sum.elim (fun _ : Fin n₁ => none) (fun _ : Fin n₂ => none) (finSumFinEquiv.symm i))
      inc out := by
    rw [elim_none_eq, elim_none_eq]
    exact h
  exact map_tprod_congr T (elim_none_eq m₁ m₂) (elim_none_eq n₁ n₂) h' h
    (rec_heq_append T x₁ x₂) (rec_heq_append T y₁ y₂) (map_union_tprod T h₁ h₂ h' hu e₁ e₂)

/-- **The disc is the unit of the pants.** In every theory the product of the disc with two holes,
applied to the vector of the disc and to `x`, is `x`. -/
theorem map_disc_mul (D : DiscHoles 2) (E : DiscHoles 0) {e : T.H none}
    (he : T.map (E.surface L) (E.isEnumeration_surface L) (⨂ₜ[k] i : Fin 0, i.elim0) =
      ⨂ₜ[k] _, e) (x : T.H none) :
    T.map (D.surface L) (D.isEnumeration_surface L) (⨂ₜ[k] i, ![e, x] i) = ⨂ₜ[k] _, x := by
  let F : DiscHoles 1 :=
    { centre := fun _ => 0
      radius := fun _ => 1 / 2
      radius_pos := fun _ => by norm_num
      norm_add_lt := fun _ => by norm_num
      add_lt_norm_sub := fun i j h => absurd (Subsingleton.elim i j) h }
  have hF : T.map (F.surface L) (F.isEnumeration_surface L) (⨂ₜ[k] _ : Fin 1, x) = ⨂ₜ[k] _, x :=
    LinearMap.congr_fun (T.map_identity (F.isEnumeration_surface L) (F.isIdentity_surface L rfl)) _
  have hU := map_union_append T (E.isEnumeration_surface L) (F.isEnumeration_surface L)
    (E.isEnumeration_union F L) (isFreeUnion_disjointUnion _ _ _ _) he hF
  have hS := LinearMap.congr_fun (T.map_sewing (E.isEnumeration_union F L)
    (D.isEnumeration_surface L) ((D.fill E F).isEnumeration_surface L) (D.isSewing_fill E F L))
    (⨂ₜ[k] i, Fin.append (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => x) i)
  have hI := LinearMap.congr_fun (T.map_identity ((D.fill E F).isEnumeration_surface L)
    ((D.fill E F).isIdentity_surface L rfl))
    (⨂ₜ[k] i, Fin.append (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => x) i)
  rw [LinearMap.comp_apply, hU] at hS
  have hx : Fin.append (fun i : Fin 0 => (i.elim0 : T.H none)) (fun _ : Fin 1 => x) = fun _ => x :=
    funext fun i => by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => rw [Fin.append_right]
  have hex : Fin.append (fun _ : Fin 1 => e) (fun _ : Fin 1 => x) = ![e, x] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hex] at hS
  refine (hS.symm.trans hI).trans ?_
  rw [hx]
  rfl

end Theory

end ComplementaryLemmas.DiscHoles

end
