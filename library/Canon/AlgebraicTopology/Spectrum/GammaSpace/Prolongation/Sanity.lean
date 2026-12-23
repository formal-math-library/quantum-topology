import Canon.AlgebraicTopology.Spectrum.GammaSpace.Prolongation

universe u

open CategoryTheory Limits Opposite Simplicial FinBasedSet GammaSpace

noncomputable section

namespace GammaSpace.ProlongationSanity

/-- The representable Γ-set `Γ(1₊, -)`, `A ↦ A` (based maps `1₊ → A`). -/
abbrev G1 : FinBasedSet ⥤ Type := coyoneda.obj (op (plus 1))

/-- The constant based map `1₊ → 1₊` at the basepoint. -/
def constOne : plus 1 ⟶ plus 1 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩

/-- The based map `0₊ → n₊`. -/
def fromZero (n : ℕ) : plus 0 ⟶ plus n := ObjectProperty.homMk ⟨fun _ => none, rfl⟩

/-- The based map `1₊ → 0₊`. -/
def toZero : plus 1 ⟶ plus 0 := ObjectProperty.homMk ⟨fun _ => none, rfl⟩

/-- No element of `F(0₊)` is degenerate. -/
theorem not_isDegenerate_zero (F : FinBasedSet ⥤ Type u) (x : F.obj (plus 0)) :
    ¬ IsDegenerate F x := by
  rintro ⟨n, hn, -⟩
  omega

/-- The identity `1₊ → 1₊ ∈ Γ(1₊, 1₊)` is non-degenerate. -/
theorem not_isDegenerate_id : ¬ IsDegenerate G1 (𝟙 (plus 1) : G1.obj (plus 1)) := by
  rintro ⟨n, hn, α, y, hy⟩
  obtain rfl : n = 0 := by omega
  have h := congrArg (fun f : plus 1 ⟶ plus 1 => f.hom.toFun (some 0)) hy
  change α.hom.toFun (y.hom.toFun (some 0)) = some 0 at h
  rw [Subsingleton.elim (α := Option (Fin 0)) (y.hom.toFun (some 0)) none] at h
  cases (α.hom.map_point.symm.trans h)

/-- The constant map `1₊ → 1₊` at the basepoint is degenerate: it factors through `0₊`. -/
theorem isDegenerate_constOne : IsDegenerate G1 (constOne : G1.obj (plus 1)) :=
  ⟨0, rfl, fromZero 1, toZero, rfl⟩

/-- `C_0(K)` is the one-point set of the empty tuple. -/
theorem distinctTuples_zero {K : Type} (k₀ : K) : distinctTuples k₀ 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- `C_2(1₊) = ∅`: `1₊` has a single non-basepoint. -/
theorem distinctTuples_two_plusOne : distinctTuples (none : Option (Fin 1)) 2 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun s ⟨hinj, hne⟩ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hne 0)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hne 1)
  have h : s 0 = s 1 := by rw [ha, hb, Subsingleton.elim a b]
  exact absurd (hinj h) (by decide)

/-- A tuple with a basepoint coordinate is not in `C_1(1₊)`. -/
theorem const_none_notMem_distinctTuples :
    (fun _ => none) ∉ distinctTuples (none : Option (Fin 1)) 1 :=
  fun h => h.2 0 rfl

/-- Every `(y, ()) ∈ F(0₊) × K⁰` has the reduction datum `(id, id, (), y)`. -/
theorem nonempty_reductionDatum_zero (F : FinBasedSet ⥤ Type u) {K : Type} (k₀ : K)
    (y : F.obj (plus 0)) : Nonempty (ReductionDatum F k₀ y Fin.elim0) :=
  ⟨{ k := 0, l := 0, σ := 𝟙 _, surjective_σ := fun b => ⟨b, rfl⟩, δ := 𝟙 _,
     injective_δ := fun _ _ h => h, u := Fin.elim0,
     u_mem := ⟨fun i => i.elim0, fun i => i.elim0⟩, x := y,
     not_isDegenerate := not_isDegenerate_zero F y, map_σ := rfl,
     s_eq := funext fun i => i.elim0 }⟩

/-- Every reduction datum of `(id, (∗)) ∈ Γ(1₊, 1₊) × (1₊)¹` has `k = 0`: a basepoint coordinate
is collapsed by `σ`. -/
theorem reductionDatum_id_none_k (d : ReductionDatum G1 (none : Option (Fin 1))
    (𝟙 (plus 1) : G1.obj (plus 1)) (fun _ => none)) : d.k = 0 := by
  obtain ⟨k, l, σ, hσ, δ, hδ, u, hu, x, hx, hmap, hs⟩ := d
  show k = 0
  by_contra hk
  have h0 : σ.hom.toFun (some 0) = none := by
    have e := congrFun hs 0
    rcases h : σ.hom.toFun (some 0) with _ | j
    · rfl
    · rw [h] at e
      exact absurd e.symm (hu.2 j)
  obtain ⟨a, ha⟩ := hσ (some ⟨0, Nat.pos_of_ne_zero hk⟩)
  rcases a with _ | a
  · cases ha.symm.trans σ.hom.map_point
  · rw [Subsingleton.elim a 0, h0] at ha
    cases ha

/-- Every reduction datum of `(const, (1)) ∈ Γ(1₊, 1₊) × (1₊)¹` has `l = 0`: the representative
`x` must be non-degenerate, so `const` is reduced to `0₊`. -/
theorem reductionDatum_const_some_l (d : ReductionDatum G1 (none : Option (Fin 1))
    (constOne : G1.obj (plus 1)) (fun _ => some 0)) : d.l = 0 := by
  obtain ⟨k, l, σ, hσ, δ, hδ, u, hu, x, hx, hmap, hs⟩ := d
  show l = 0
  have hk := Fintype.card_le_of_surjective (α := Option (Fin 1)) (β := Option (Fin k)) _ hσ
  have hl := Fintype.card_le_of_injective (α := Option (Fin l)) (β := Option (Fin k)) _ hδ
  simp only [Fintype.card_option, Fintype.card_fin] at hk hl
  rcases l with _ | _ | l
  · rfl
  · exfalso
    apply hx
    have hx0 : x.hom.toFun (some 0) = none := by
      apply hδ
      have e := congrArg (fun f : plus 1 ⟶ plus k => f.hom.toFun (some 0)) hmap
      exact e.symm.trans (σ.hom.map_point.trans δ.hom.map_point.symm)
    refine ⟨0, rfl, fromZero _, toZero, InducedCategory.hom_ext (Pointed.Hom.ext
      (funext fun o => ?_))⟩
    rcases o with _ | i
    · exact x.hom.map_point.symm
    · rw [show i = 0 from Fin.ext (Nat.lt_one_iff.1 i.isLt)]
      exact hx0.symm
  · omega

/-- A reduction datum of `(id, (1)) ∈ Γ(1₊, 1₊) × (1₊)¹` (Schwede, proof of Proposition B.24 (ii)):
`σ = δ = id`, `u = (1) ∈ C_1(1₊)` and the non-degenerate `x = id`; here `k = l = 1`. -/
def reductionDatum_id_some : ReductionDatum G1 (none : Option (Fin 1))
    (𝟙 (plus 1) : G1.obj (plus 1)) (fun _ => some 0) where
  k := 1
  l := 1
  σ := 𝟙 _
  surjective_σ b := ⟨b, rfl⟩
  δ := 𝟙 _
  injective_δ _ _ h := h
  u _ := some 0
  u_mem := ⟨fun i j _ => Subsingleton.elim i j, fun _ => Option.some_ne_none _⟩
  x := 𝟙 (plus 1)
  not_isDegenerate := not_isDegenerate_id
  map_σ := rfl
  s_eq := rfl

/-- The Γ-subspace `X ⊆ X`. -/
def topSubspace (X : GammaSpace.{u}) : X.Subspace :=
  ⟨⊤, ⟨X.property.some.default, trivial⟩⟩

/-- Each level of the inclusion `E ⟶ X` is a topological embedding (subspace topology). -/
theorem isEmbedding_ι {X : GammaSpace.{u}} (E : X.Subspace) (A : FinBasedSet) :
    Topology.IsEmbedding (E.ι.hom.app A) :=
  Topology.IsEmbedding.subtypeVal

/-- The image of `E(A) → X(A)` is the subset `E(A)`. -/
theorem range_ι {X : GammaSpace.{u}} (E : X.Subspace) (A : FinBasedSet) :
    Set.range (E.ι.hom.app A) = E.toSubfunctor.obj A :=
  Subtype.range_coe

/-- The inclusion of the top Γ-subspace is surjective at every level. -/
theorem surjective_topSubspace_ι (X : GammaSpace.{u}) (A : FinBasedSet) :
    Function.Surjective ((topSubspace X).ι.hom.app A) :=
  fun x => ⟨⟨x, trivial⟩, rfl⟩

/-- Degenerate case: every Γ-subspace is all of `X(0₊)` at `0₊` (`X(0₊)` is a point and `E(0₊)`
is nonempty), so the empty subfunctor is not a Γ-subspace. -/
theorem toSubfunctor_obj_zero {X : GammaSpace.{u}} (E : X.Subspace) :
    E.toSubfunctor.obj (plus 0) = Set.univ := by
  obtain ⟨x, hx⟩ := E.nonempty_zero
  refine Set.eq_univ_of_forall fun y => ?_
  let ⟨h⟩ := X.property
  exact (show y = x from (h.uniq y).trans (h.uniq x).symm) ▸ hx

/-- The support filtration `X[m] ⊆ X` as a Γ-subspace; `X[m](0₊) = X(0₊)` since `X(0₊)` is
a point. -/
def supportSubspace (X : GammaSpace.{u}) (m : ℕ) : X.Subspace :=
  ⟨X.supportFiltration m, ⟨X.property.some.default, Set.mem_iUnion.2
    ⟨ObjectProperty.homMk ⟨fun _ => none, rfl⟩,
      X.obj.map (fromZero m) X.property.some.default, X.property.some.uniq _⟩⟩⟩

/-- The Γ-subspace `Γ²[1] ⊆ Γ²` of the representable `Γ²(A) = A²` (Schwede, Symmetric spectra,
§7.4, the support filtration): the pairs of `A²` with at most one distinct non-basepoint value. -/
def representableTwoSupportOne : (representable.{0} 2).Subspace :=
  supportSubspace (representable.{0} 2) 1

/-- `Γ²[1]` is a proper Γ-subspace: `id ∈ Γ²(2₊)` does not factor through `1₊`. -/
theorem representableTwoSupportOne_ne_top :
    (representableTwoSupportOne.toSubfunctor.obj (plus 2)) ≠ Set.univ := by
  intro h
  have hx : (⟨𝟙 (plus 2)⟩ : ULift (plus 2 ⟶ plus 2)) ∈
      representableTwoSupportOne.toSubfunctor.obj (plus 2) := h ▸ Set.mem_univ _
  obtain ⟨α, x, hx⟩ := Set.mem_iUnion.1 hx
  have e : ∀ o, α.hom.toFun (x.down.hom.toFun o) = o := fun o =>
    congrArg (fun f : ULift (plus 2 ⟶ plus 2) => f.down.hom.toFun o) hx
  have hinj : Function.Injective x.down.hom.toFun := fun a b hab => by
    rw [← e a, ← e b, hab]
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_option, Fintype.card_fin] at this
  omega

end GammaSpace.ProlongationSanity
