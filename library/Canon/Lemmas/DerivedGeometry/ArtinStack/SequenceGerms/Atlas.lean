import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineFibreProduct
import Canon.Lemmas.DerivedGeometry.ArtinStack.SequenceGerms
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteTargets

/-!
# The universal sequence

The affine of a universal sequence covers the germs of sequences.  Its fibre product with the affine
of another sequence is an increasing union of affine spaces of all finite dimensions, and only the
empty affine is smooth over that: on any other, two terms of the sequences agree, and they cease to
when one of them is moved, which does not change the germ.

## Main definitions and results

* `DerivedGeometry.IsMovable e x`: the function `x` can be moved without changing the element `e`.
* `DerivedGeometry.IsMovable.subsingleton`: a smooth affine on which a movable function is fixed is
  empty.
* `DerivedGeometry.sequenceGerms.exists_isUniversalSequence`: the universal sequence.
* `DerivedGeometry.sequenceGerms.isJointlySurjective`: it covers the germs of sequences.
* `DerivedGeometry.sequenceGerms.subsingleton`: the affines smooth over its base changes to affines
  are empty.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Filter FurtherNotions
open DerivedGeometry.animatedAlgebras (piZero)
open DerivedGeometry.pointFibreProduct (pointArrow)
open SSet.Truncated.HomotopyCategory (homMk)
open scoped nonZeroDivisors

noncomputable section

/-! ### Maps of algebras -/

namespace CommAlgCat

variable {k : Type u} [CommRing k] {A B C K U : CommAlgCat.{u} k}

/-- The values of a composite are those of its second map. -/
theorem hom_eq_of_comp_eq {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) {a : A} {b : B}
    (hb : f.hom a = b) : g.hom b = h.hom a := by
  subst w hb
  rfl

/-- Composites agree when they do after isomorphisms of their last two algebras. -/
theorem comp_eq_of_comp_eq {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ C} {i : C ≅ K} {j : B ⟶ U}
    {ε : U ⟶ K} {φ : A ⟶ U} {γ : A ⟶ K} (hp : p ≫ j = φ) (hq : q ≫ i.hom = j ≫ ε)
    (hφ : φ ≫ ε = γ) (hr : r ≫ i.hom = γ) : p ≫ q = r :=
  (cancel_mono i.hom).1 (by rw [Category.assoc, hq, reassoc_of% hp, hφ, hr])

/-- A difference is a non-zero-divisor when it is one after an isomorphism. -/
theorem sub_mem_nonZeroDivisors {p : A ⟶ C} {q : B ⟶ C} (i : C ≅ U) {φ : A ⟶ U} {ψ : B ⟶ U}
    (hp : p ≫ i.hom = φ) (hq : q ≫ i.hom = ψ) {a : A} {b : B} {X : U}
    (h : φ.hom a = ψ.hom b + X) (hX : X ∈ U⁰) : p.hom a - q.hom b ∈ C⁰ := by
  subst hp hq
  have hx : i.hom.hom (p.hom a - q.hom b) = X := (map_sub _ _ _).trans (sub_eq_of_eq_add' h)
  exact mem_nonZeroDivisors_of_injective (f := i.hom.hom)
    (ConcreteCategory.bijective_of_isIso i.hom).1 (hx.symm ▸ hX)

/-- A retract of the zero algebra is zero. -/
theorem subsingleton_of_comp_eq_id {f : A ⟶ B} {g : B ⟶ A} (h : f ≫ g = 𝟙 A)
    (_ : Subsingleton B) : Subsingleton A :=
  ⟨fun x y ↦ (congrArg (fun φ ↦ φ.hom x) h).symm.trans
    ((congrArg g.hom (Subsingleton.elim (f.hom x) (f.hom y))).trans (congrArg (fun φ ↦ φ.hom y) h))⟩

/-- The spectrum of an algebra covers those of its retracts. -/
theorem mem_range_comap_of_comp_eq_id {f : A ⟶ B} {g : B ⟶ A} (h : f ≫ g = 𝟙 A)
    (p : PrimeSpectrum A) : p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) :=
  ⟨PrimeSpectrum.comap g.hom.toRingHom p,
    congrArg (fun φ : A ⟶ A ↦ PrimeSpectrum.comap φ.hom.toRingHom p) h⟩

end CommAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-! ### Points and elements -/

section

variable {F : CommAlgCat.{u} k ⥤ Type (u + 1)} {R : CommAlgCat.{u} k}
  {y z v v' : (elementsPrestack F).points _⦋0⦌}

/-- An element over an algebra is that of a point, and maps of algebras to it are arrows to that
point. -/
theorem exists_elementAt_eq (b : F.obj R) : ∃ (v : (elementsPrestack F).points _⦋0⦌)
    (i : pointRing (piZero k) (elementsPrestack F).proj v ≅ R), F.map i.hom (elementAt v) = b ∧
      ∀ {y : (elementsPrestack F).points _⦋0⦌}
        {φ : pointRing (piZero k) (elementsPrestack F).proj y ⟶ R}, F.map φ (elementAt y) = b →
          ∃ e : Edge y v, pointMap (piZero k) (elementsPrestack F).proj e ≫ i.hom = φ :=
  ⟨(classicalPoint b).pt, (classicalPoint b).ringIso, value_classicalPoint b, fun {y φ} h ↦ by
    subst h
    exact exists_edge_classicalPoint y φ⟩

/-- The same for a given point over a discrete algebra. -/
theorem exists_ringIso (hv : (elementsPrestack F).proj.app _ v = discreteVertex R) :
    ∃ i : pointRing (piZero k) (elementsPrestack F).proj v ≅ R,
      ∀ {y : (elementsPrestack F).points _⦋0⦌}
        {φ : pointRing (piZero k) (elementsPrestack F).proj y ⟶ R},
          F.map φ (elementAt y) = F.map i.hom (elementAt v) →
            ∃ e : Edge y v, pointMap (piZero k) (elementsPrestack F).proj e ≫ i.hom = φ := by
  obtain ⟨b, hb⟩ : ∃ b : F.obj R, value ⟨v, R, hv⟩ = b := ⟨_, rfl⟩
  obtain rfl := (eq_classicalPoint_iff hv b).2 hb
  refine ⟨(classicalPoint b).ringIso, fun {y φ} h ↦ ?_⟩
  obtain rfl := h.trans (value_classicalPoint b)
  exact exists_edge_classicalPoint y φ

/-- Triangles of points that end over a discrete algebra commute if they do on components. -/
theorem homMk_comp_eq (hv' : (elementsPrestack F).proj.app _ v' = discreteVertex R) {e₁ : Edge y v}
    {ε : Edge v v'} {e₂ : Edge y v'}
    (h : pointMap (piZero k) (elementsPrestack F).proj e₁ ≫
      pointMap (piZero k) (elementsPrestack F).proj ε =
        pointMap (piZero k) (elementsPrestack F).proj e₂) :
    homMk e₁.toTruncated ≫ homMk ε.toTruncated = homMk e₂.toTruncated := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (elementsPrestack F).property
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homMk e₁.toTruncated ≫ homMk ε.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e₁ ε c).2 hc.symm
  have hc' : pointMap (piZero k) (elementsPrestack F).proj c =
      pointMap (piZero k) (elementsPrestack F).proj e₂ :=
    (nerve.homEquiv_comp (t.map ((elementsPrestack F).proj ≫ piZero k))).symm.trans h
  have hs (e : Edge y v') : Prestack.Sends e (pointMap (piZero k) (elementsPrestack F).proj e) :=
    ((nerve.mk₁_homEquiv_apply (e.map ((elementsPrestack F).proj ≫ piZero k))).trans
      (ComposableArrows.mk₁_hom _)).symm
  obtain ⟨w, hw, hwe⟩ := Prestack.exists_vertical_comp hv' hv' c e₂ (hc' ▸ hs c) (hs e₂)
  obtain rfl : w = Edge.id v' := by
    refine Edge.ext ((isDiscreteLeftFibration_nerveElements (piZero k) F).simplex_ext ?_ ?_)
    · rw [Edge.id_edge, σ_naturality_apply]
      exact hw.trans (congrArg ((animatedAlgebras k).σ 0) hv'.symm)
    · exact (vertexOf_zero_one _).trans (w.src_eq.trans ((vertexOf_zero_one _).trans
        (Edge.id v').src_eq).symm)
  exact hc.symm.trans ((Category.comp_id _).symm.trans ((congrArg (homMk c.toTruncated ≫ ·)
    (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans hwe))

/-! ### Functions that can be moved -/

/-- The function `x` on an affine *can be moved* without changing the element `e`: every map `γ` to
an algebra `K` extends to the affine line over `K` by a map that moves `x` by the coordinate and
keeps `e`. -/
def IsMovable {A : CommAlgCat.{u} k} (e : F.obj A) (x : A) : Prop :=
  ∀ {K : CommAlgCat.{u} k} (γ : A ⟶ K), ∃ (U : CommAlgCat.{u} k) (C : K ⟶ U) (ε : U ⟶ K) (X : U)
    (φ : A ⟶ U), C ≫ ε = 𝟙 K ∧ φ ≫ ε = γ ∧ X ∈ U⁰ ∧ φ.hom x = C.hom (γ.hom x) + X ∧
      F.map φ e = F.map (γ ≫ C) e

variable {x : pointRing (piZero k) (elementsPrestack F).proj y}
  {a : pointRing (piZero k) (elementsPrestack F).proj z}

/-- If a movable function `x` agrees with a function `a` at a point over a discrete algebra, then
that point extends to the affine line over the algebra, where `x - a` is the coordinate. -/
theorem IsMovable.exists_edges (hx : IsMovable (elementAt y) x)
    (hv' : (elementsPrestack F).proj.app _ v' = discreteVertex R) (g₁ : Edge y v') (g₂ : Edge z v')
    (h : (pointMap (piZero k) (elementsPrestack F).proj g₁).hom x =
      (pointMap (piZero k) (elementsPrestack F).proj g₂).hom a) :
    ∃ (v : (elementsPrestack F).points _⦋0⦌) (e₁ : Edge y v) (e₂ : Edge z v) (ε : Edge v v'),
      homMk e₁.toTruncated ≫ homMk ε.toTruncated = homMk g₁.toTruncated ∧
      homMk e₂.toTruncated ≫ homMk ε.toTruncated = homMk g₂.toTruncated ∧
      (pointMap (piZero k) (elementsPrestack F).proj e₁).hom x -
        (pointMap (piZero k) (elementsPrestack F).proj e₂).hom a ∈
          (pointRing (piZero k) (elementsPrestack F).proj v)⁰ := by
  obtain ⟨i', h'⟩ := exists_ringIso hv'
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ, pointMap (piZero k) (elementsPrestack F).proj g₁ ≫ i'.hom = γ := ⟨_, rfl⟩
  obtain ⟨γ₂, hγ₂⟩ : ∃ γ, pointMap (piZero k) (elementsPrestack F).proj g₂ ≫ i'.hom = γ := ⟨_, rfl⟩
  obtain ⟨U, C, ε, X, φ, hC, hφε, hX, hφx, hφ⟩ := hx γ₁
  obtain ⟨v, i, hi, hv⟩ := exists_elementAt_eq (F.map (γ₁ ≫ C) (elementAt y))
  obtain ⟨e₁, he₁⟩ := hv hφ
  obtain ⟨e₂, he₂⟩ := hv (φ := γ₂ ≫ C) (by
    rw [← hγ₁, ← hγ₂]
    simp only [Functor.map_comp_apply, map_elementAt])
  obtain ⟨e, he⟩ := h' (φ := i.hom ≫ ε) (by
    rw [Functor.map_comp_apply, hi, ← Functor.map_comp_apply, Category.assoc, hC, Category.comp_id,
      ← hγ₁, Functor.map_comp_apply, map_elementAt])
  have h₁ := CommAlgCat.comp_eq_of_comp_eq he₁ he hφε hγ₁
  have h₂ := CommAlgCat.comp_eq_of_comp_eq he₂ he (by rw [Category.assoc, hC, Category.comp_id]) hγ₂
  refine ⟨v, e₁, e₂, e, homMk_comp_eq hv' h₁, homMk_comp_eq hv' h₂, ?_⟩
  refine CommAlgCat.sub_mem_nonZeroDivisors i he₁ he₂ (hφx.trans (congrArg (C.hom · + X) ?_)) hX
  exact (CommAlgCat.hom_eq_of_comp_eq hγ₁ rfl).symm.trans (CommAlgCat.hom_eq_of_comp_eq hγ₂ h.symm)

/-- **An affine smooth over the fibre product of two affines** on which a movable function agrees
with a function of the second affine is empty. -/
theorem IsMovable.subsingleton (hx : IsMovable (elementAt y) x) {w : (affineFibreProduct y z) _⦋0⦌}
    (hw : IsAffineMorphismWith (affineFibreProduct.proj (elementsPrestack F).proj y z)
      {e | animatedAlgebras.IsSmooth e}
      (altSlice.forget (SSet.const w : Δ[0] ⟶ affineFibreProduct y z)))
    (h : (pointMap (piZero k) (elementsPrestack F).proj (slicePointEdge w.1.1)).hom x =
      (pointMap (piZero k) (elementsPrestack F).proj (pointArrow w)).hom a) :
    Subsingleton (pointRing (piZero k)
      (affineFibreProduct.proj (elementsPrestack F).proj y z) w) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (elementsPrestack F).property
  obtain ⟨c, hc, e, he⟩ := exists_edge_discretePoint
    (p := affineFibreProduct.proj (elementsPrestack F).proj y z)
    (affineFibreProduct.leftFibrations_proj (elementsPrestack F).property y z) w (𝟙 _)
  have hc' : (elementsPrestack F).proj.app _ ((altSlice.forget
    (SSet.const y : Δ[0] ⟶ (elementsPrestack F).points)).app _ c.1.1) = discreteVertex _ := hc
  have h' := affineFibreProduct.eq_of_edge (q := (elementsPrestack F).proj) e h
  obtain ⟨v, e₁, e₂, ε, h₁, h₂, h₃⟩ := hx.exists_edges hc' (slicePointEdge c.1.1) (pointArrow c) h'
  exact CommAlgCat.subsingleton_of_comp_eq_id he (affineFibreProduct.subsingleton
    (q := (elementsPrestack F).proj) (elementsPrestack F).property hw e h h₁ h₂ h₃)

end

/-! ### Sequences -/

/-- The maps of algebras out of `A` are the sequences of elements, by their values on `x`. -/
def IsUniversalSequence {A : CommAlgCat.{u} k} (x : ℕ → A) : Prop :=
  ∀ {S : CommAlgCat.{u} k} (s : ℕ → S), ∃! φ : A ⟶ S, ∀ n, φ.hom (x n) = s n

namespace sequenceGerms

variable {A : CommAlgCat.{u} k} {x : ℕ → A} {y z : (elementsPrestack (sequenceGerms k)).points _⦋0⦌}
  {ξ : ℕ → pointRing (piZero k) (elementsPrestack (sequenceGerms k)).proj y}

/-- A term of a universal sequence can be moved without changing the germ. -/
theorem isMovable (hx : IsUniversalSequence x) (N : ℕ) :
    IsMovable (F := sequenceGerms k) (sequenceGerm x) (x N) := fun {K} γ ↦ by
  let U : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial K)
  let C : K ⟶ U := CommAlgCat.ofHom Polynomial.CAlgHom
  let ε : U ⟶ K := CommAlgCat.ofHom ((Polynomial.aeval (0 : K)).restrictScalars k)
  have hC (c : K) : ε.hom (C.hom c) = c := Polynomial.aeval_C (0 : K) c
  have hX : ε.hom Polynomial.X = 0 := Polynomial.aeval_X (0 : K)
  obtain ⟨φ, hφ, -⟩ := hx fun n ↦ C.hom (γ.hom (x n)) + if n = N then Polynomial.X else 0
  refine ⟨U, C, ε, Polynomial.X, φ, CommAlgCat.hom_ext (AlgHom.ext hC), ?_,
    Polynomial.X_mem_nonzeroDivisors, by rw [hφ, if_pos rfl], ?_⟩
  · refine (hx fun n ↦ γ.hom (x n)).unique (fun n ↦ ?_) fun n ↦ rfl
    refine (congrArg ε.hom (hφ n)).trans ((map_add _ _ _).trans ?_)
    rw [hC, apply_ite ε.hom, hX, map_zero, ite_self, add_zero]
  · rw [map_sequenceGerm, map_sequenceGerm, sequenceGerm_eq_iff]
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [hφ, if_neg hn.ne', add_zero]
    rfl

/-- **There is a universal sequence.** -/
theorem exists_isUniversalSequence : ∃ (y : (elementsPrestack (sequenceGerms k)).points _⦋0⦌)
    (ξ : ℕ → pointRing (piZero k) (elementsPrestack (sequenceGerms k)).proj y),
      elementAt y = sequenceGerm ξ ∧ IsUniversalSequence ξ := by
  obtain ⟨P, x, hx⟩ : ∃ (P : CommAlgCat.{u} k) (x : ℕ → P), IsUniversalSequence x :=
    ⟨CommAlgCat.of k (MvPolynomial ℕ k), MvPolynomial.X, fun s ↦ ⟨CommAlgCat.ofHom
      (MvPolynomial.aeval s), fun n ↦ MvPolynomial.aeval_X s n, fun _ h ↦ CommAlgCat.hom_ext
        (MvPolynomial.algHom_ext fun n ↦ (h n).trans (MvPolynomial.aeval_X s n).symm)⟩⟩
  obtain ⟨y, i, hi, -⟩ := exists_elementAt_eq (F := sequenceGerms k) (sequenceGerm x)
  refine ⟨y, fun n ↦ i.inv.hom (x n), ?_, fun s ↦ ?_⟩
  · rw [← map_sequenceGerm, ← hi, ← Functor.map_comp_apply, Iso.hom_inv_id, Functor.map_id_apply]
  · obtain ⟨φ, hφ, h⟩ := hx s
    exact ⟨i.hom ≫ φ, fun n ↦ (congrArg (fun ψ ↦ ψ.hom (x n)) (i.inv_hom_id_assoc φ)).trans (hφ n),
      fun ψ hψ ↦ i.inv_comp_eq.1 (h (i.inv ≫ ψ) hψ)⟩

/-- **The affines smooth over the base changes of a universal sequence** to affines are empty. -/
theorem subsingleton (hy : elementAt y = sequenceGerm ξ) (hξ : IsUniversalSequence ξ)
    {w : (affineFibreProduct y z) _⦋0⦌} (hw : IsAffineMorphismWith
      (affineFibreProduct.proj (elementsPrestack (sequenceGerms k)).proj y z)
      {e | animatedAlgebras.IsSmooth e}
      (altSlice.forget (SSet.const w : Δ[0] ⟶ affineFibreProduct y z))) :
    Subsingleton (pointRing (piZero k)
      (affineFibreProduct.proj (elementsPrestack (sequenceGerms k)).proj y z) w) := by
  obtain ⟨a, ha⟩ := exists_sequenceGerm (elementAt z)
  have h := (map_elementAt (slicePointEdge w.1.1)).trans (map_elementAt (pointArrow w)).symm
  rw [hy, ha, map_sequenceGerm, map_sequenceGerm, sequenceGerm_eq_iff] at h
  obtain ⟨N, hN⟩ := h.exists
  have hm : IsMovable (elementAt y) (ξ N) := by
    rw [hy]
    exact isMovable hξ N
  exact hm.subsingleton hw hN

/-- So they are smooth over these affines. -/
theorem isSmooth_edge (hy : elementAt y = sequenceGerm ξ) (hξ : IsUniversalSequence ξ)
    {w : (affineFibreProduct y z) _⦋0⦌} (hw : IsAffineMorphismWith
      (affineFibreProduct.proj (elementsPrestack (sequenceGerms k)).proj y z)
      {e | animatedAlgebras.IsSmooth e}
      (altSlice.forget (SSet.const w : Δ[0] ⟶ affineFibreProduct y z))) :
    animatedAlgebras.IsSmooth
      ((elementsPrestack (sequenceGerms k)).proj.app _ (pointFibreProduct.edge w)) :=
  affineFibreProduct.isSmooth_edge (subsingleton hy hξ hw)

/-- **A universal sequence covers** the germs of sequences. -/
theorem isJointlySurjective (hy : elementAt y = sequenceGerm ξ) (hξ : IsUniversalSequence ξ) :
    IsJointlySurjective (piZero k) (elementsPrestack (sequenceGerms k)).proj
      fun _ : PUnit.{u + 2} ↦ y := fun v p ↦ by
  obtain ⟨a, ha⟩ := exists_sequenceGerm (elementAt v)
  obtain ⟨φ, hφ, -⟩ := hξ a
  obtain ⟨z, i, -, h⟩ := exists_elementAt_eq (elementAt v)
  obtain ⟨e, he⟩ := h (φ := 𝟙 _) (Functor.map_id_apply _ _ _)
  obtain ⟨e', -⟩ := h (φ := φ) (by rw [hy, ha, map_sequenceGerm, funext hφ])
  exact ⟨PUnit.unit, z, e, e', CommAlgCat.mem_range_comap_of_comp_eq_id he p⟩

end sequenceGerms

end DerivedGeometry
