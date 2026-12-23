import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Doubles
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Frames
import Canon.CobordismSingularities.Proofs.Excision.StandInFamily

/-!
# The family of a product of a configuration with a link

The points of the products of the parts of a configuration with a link form a family of bordisms,
their values form a field, and the frames of the values in the orthant are tangent to it.

## Main definitions

* `CobordismSingularities.Collar.productFamily hn hx hσ`: the family with its field.

## Main results

* `CobordismSingularities.Collar.isBordismFamily_productPart`: a product is a family of bordisms.
* `CobordismSingularities.Collar.isProductValue_value_productFamily`: its values.
* `CobordismSingularities.Collar.liftVector_mem_verticalTangent_productPart`: its tangents.
* `CobordismSingularities.Collar.strata_productFamily`: its strata are those of the product.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X Y : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ}
  {a : SimplexCategory}

/-- The doubles of a product by their codimensions. -/
def productDouble (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType Y)) m K a) (β : Fin m) :
    Fin (k + 2) → Set (Point n a.len) :=
  Fin.lastCases (wallDouble k σ β) (sumDouble x σ β)

variable {x : X.Label (Fin.last k).succ}
  {σ : StructuredFamily (fieldStructure (configType Y)) m K a} {β : Fin m}

/-- The doubles of a product are families of bordisms. -/
theorem isBordismFamilyOfDim_productDouble (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (i : Fin (k + 2)) :
    IsBordismFamilyOfDim (n - (i : ℕ)) σ.family.intervals (productDouble x σ β i) := by
  induction i using Fin.lastCases with
  | last => simpa [productDouble] using isBordismFamilyOfDim_wallDouble hn h
  | cast i => simpa [productDouble] using isBordismFamilyOfDim_sumDouble hn hx h i

/-- A product consists of its doubles with stand-ins. -/
theorem productPart_eq_iUnion (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) :
    productPart x σ β = ⋃ i : Fin (k + 2), standInPoints n i (productDouble x σ β i) := by
  ext p
  rw [mem_productPart_iff_double hn hx h, mem_iUnion]
  constructor
  · rintro (hp | ⟨j, hp⟩)
    · exact ⟨Fin.last _, by simpa [standInPoints, productDouble] using hp⟩
    · exact ⟨j.castSucc, by simpa [standInPoints, productDouble] using hp⟩
  · rintro ⟨i, hp⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (by simpa [standInPoints, productDouble] using hp)
    | cast i => exact Or.inr ⟨i, by simpa [standInPoints, productDouble] using hp⟩

/-- **A product of a part with a link is a family of bordisms.** -/
theorem isBordismFamily_productPart (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) : IsBordismFamily σ.family.intervals (productPart x σ β) := by
  rw [productPart_eq_iUnion hn hx h]
  exact isBordismFamily_iUnion_standInPoints Fin.val_injective (fun i ↦ by omega)
    (isBordismFamilyOfDim_productDouble hn hx h)

/-- The tangent vectors of a double of a product lift to tangent vectors of the product. -/
theorem liftVector_mem_verticalTangent_of_productDouble (hn : k < n)
    (hx : X.IsLink (Fin.last k) x) (h : IsConfigPart σ β) {i : Fin (k + 2)} {p : Point n a.len}
    (hp : p ∈ standInPoints n i (productDouble x σ β i)) {e : Ambient n}
    (he : e ∈ verticalTangent (productDouble x σ β i) (dropPoint p)) :
    liftVector e ∈ verticalTangent (productPart x σ β) p := by
  have hle := liftVector_mem_verticalTangent_standInPoints (show (i : ℕ) ≤ n by omega)
    (isBordismFamilyOfDim_productDouble hn hx h i) hp he
  refine Submodule.span_mono (tangentConeAt_mono fun q hq ↦ ?_) hle
  show (q, p.2) ∈ productPart x σ β
  rw [productPart_eq_iUnion hn hx h]
  exact mem_iUnion.2 ⟨i, hq⟩

/-- **The frames of a product are tangent to it** at its points in the orthant. -/
theorem liftVector_mem_verticalTangent_productPart (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) {p : Point n a.len} {v : ConfigValue X}
    (hv : IsProductValue x σ β p v)
    (hpos : ∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1 q) (d : Fin n) :
    liftVector (v.2 d) ∈ verticalTangent (productPart x σ β) p := by
  rcases (isProductValue_iff hn hx h).1 hv with ⟨hs, h0, hp, he⟩ | ⟨j, w, hs, hw, hp, he⟩
  · obtain ⟨e, hem, hed⟩ := hv.exists_tangent_wall hn hx h (by rw [he, codim_wallValue]) d
    rw [hed]
    have hmem : p ∈ standInPoints n (Fin.last (k + 1) : ℕ) (wallDouble k σ β) := ⟨hs, h0, hp⟩
    refine liftVector_mem_verticalTangent_of_productDouble hn hx h (i := Fin.last _) ?_ ?_
    · simpa [productDouble] using hmem
    · simpa [productDouble] using mem_verticalTangent_wallDouble h hmem.2 hem
  · obtain ⟨r, P, -, hP, hP'⟩ := exists_linkDouble hx hn j
    obtain ⟨e, hem, b, hb, hbe, vE, hvE, hed⟩ :=
      hv.exists_tangent_sum hn hx h (by rw [he, codim_linkSumValue]) hpos hP' d
    rw [hed]
    have hmem : p ∈ standInPoints n (j : ℕ) (sumDouble x σ β j) := ⟨hs, hw.fold_mem, hp⟩
    refine liftVector_mem_verticalTangent_of_productDouble hn hx h (i := j.castSucc) ?_ ?_
    · simpa [productDouble] using hmem
    · simpa [productDouble] using mem_verticalTangent_sumDouble h hP hmem.2 hem hb hbe hvE

/-! ### The family with its field -/

variable (x σ) in
/-- The value at a point of the products of the parts. -/
def productValueAt (p : Point n a.len) : ConfigValue X :=
  @Classical.epsilon _ ⟨wallValue x 0⟩ fun v ↦ ∃ β, IsProductValue x σ β p v

/-- A point of a product has its value. -/
theorem isProductValue_productValueAt (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (hσ : IsConfig σ) {p : Point n a.len} (hp : p ∈ productPart x σ β) :
    IsProductValue x σ β p (productValueAt x σ p) := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨γ, hγ⟩ := Classical.epsilon_spec
    (p := fun v ↦ ∃ γ, IsProductValue x σ γ p v) ⟨v, β, hv⟩
  rcases eq_or_ne γ β with rfl | hne
  · exact hγ
  · exact absurd ⟨v, hv⟩ (Set.disjoint_left.1 (disjoint_productPart hn hx hσ hne) ⟨_, hγ⟩)

/-- The points of the products of all parts, as a family of bordisms. -/
def productBordism (hn : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ) :
    BordismFamily n m K a.len where
  intervals := σ.family.intervals
  part := productPart x σ
  isBordismFamily β := isBordismFamily_productPart hn hx (hσ β)
  disjoint _ _ hne := disjoint_productPart hn hx hσ hne

/-- The values vary continuously over the whole family. -/
theorem continuous_productValueAt (hn : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ) :
    Continuous fun p : (productBordism hn hx hσ).total ↦ productValueAt x σ p.1 := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  let U : Set (productBordism hn hx hσ).total :=
    {q | ∀ γ, γ ≠ β → q.1 ∉ closure ((productBordism hn hx hσ).part γ)}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun γ ↦ isOpen_iInter_of_finite fun _ ↦
      (isClosed_closure.preimage continuous_subtype_val).isOpen_compl
  have hpU : p ∈ U := fun γ hne hc ↦
    Set.disjoint_left.1 ((productBordism hn hx hσ).disjoint hne)
      (((productBordism hn hx hσ).isBordismFamily γ).isClosed _ hc
        (((productBordism hn hx hσ).isBordismFamily β).mem_box _ hβ)) hβ
  have hmem : ∀ q : U, q.1.1 ∈ productPart x σ β := fun q ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.1.2
    rcases eq_or_ne γ β with rfl | hne
    · exact hγ
    · exact absurd (subset_closure hγ) (q.2 γ hne)
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds hpU)
  exact continuous_productValue (g := fun q : U ↦ q.1.1) hn hx (hσ β)
    (continuous_subtype_val.comp continuous_subtype_val)
    fun q ↦ isProductValue_productValueAt hn hx hσ (hmem q)

/-- **The product of a configuration with a link as a family with a field.** -/
def productFamily (hn : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  ⟨productBordism hn hx hσ, ({
    value := fun p ↦ productValueAt x σ p.1
    continuous_value := continuous_productValueAt hn hx hσ
    isAdmissible := fun _ ↦ trivial } : TangentField (configType X) _)⟩

variable (hn : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ)

include hn hx hσ

/-- The values of the product. -/
theorem isProductValue_value_productFamily (p : (productFamily hn hx hσ).family.total)
    (hp : p.1 ∈ (productFamily hn hx hσ).family.part β) :
    IsProductValue x σ β p.1 (value (productFamily hn hx hσ) p) :=
  isProductValue_productValueAt hn hx hσ hp

/-- **The strata of the product family are those of the product.** -/
theorem strata_productFamily (β : Fin m) :
    strata (productFamily hn hx hσ) β = productStrata x (strata σ β) := by
  rw [← image_productPart hn hx (hσ β) (productValueAt x σ)
    fun p hp ↦ isProductValue_productValueAt hn hx hσ hp]
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

end CobordismSingularities.Collar
