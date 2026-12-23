import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.LanglandsStatement.Satake.Realisation
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjective
import Canon.Lemmas.LanglandsStatement.Satake.AmbientStable
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Tests of the lattice ambient varieties

For one representation the ambient is the disjoint union of the Grassmannians of subspaces of
`t⁻ᴺ Λ₀ / tᴺ Λ₀`. For a family it is closed in the ambient of the direct sum of the family, and
every loop has the same point in both. It is smooth and projective. Its points in an algebra are the
families of direct summands of the coordinate modules, naturally, and those that are stable under
`t` form a closed subscheme. At level zero there is one point, and at a positive level there are
several.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MainEquivalence.LatticeModel
open scoped Matrix

namespace LanglandsStatement.Satake.LatticeAmbientTests

/-- The spectrum of `K` over itself. -/
abbrev self (K : Type u) [CommRing K] : Over (Spec (CommRingCat.of K)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of K)))

/-- Two points with values in a field of a Grassmannian in an empty set of coordinates are
equal. -/
theorem eq_of_isEmpty {K ι : Type u} [Field K] [Fintype ι] [IsEmpty ι] {d : ℕ}
    (p q : Spec (CommRingCat.of K) ⟶ Grassmannian.scheme K ι d)
    (hp : p ≫ Grassmannian.toBase K ι d = 𝟙 _) (hq : q ≫ Grassmannian.toBase K ι d = 𝟙 _) :
    p = q := by
  have key : ∀ p : Spec (CommRingCat.of K) ⟶ Grassmannian.scheme K ι d,
      p ≫ Grassmannian.toBase K ι d = 𝟙 _ → ∃ (J : Fin d → ι) (M : Matrix (Fin d) ι K)
        (h : IsUnit (M.submatrix id J).det), p = Grassmannian.chartPoint (k := K) M J h := by
    intro p hp
    have htop := Grassmannian.iSup_basicOpen_coordinate K ι d
    let x : (Grassmannian.scheme K ι d) := p.base (IsLocalRing.closedPoint K)
    obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1
      (htop.ge (show x ∈ (⊤ : (Grassmannian.scheme K ι d).Opens) from trivial))
    let g := Proj.awayι (Grassmannian.grading K ι d) _ (Grassmannian.coordinate_mem_grading J) one_pos
    have hrange : Set.range p.base ⊆ Set.range g.base := by
      rintro _ ⟨y, rfl⟩
      obtain rfl : y = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
      have : x ∈ g.opensRange := by rw [Proj.opensRange_awayι]; exact hJ
      exact this
    obtain ⟨M, h, hM⟩ := Grassmannian.exists_chartPoint_eq J (IsOpenImmersion.lift g p hrange) (by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, hp, Algebra.algebraMap_self]
      exact (Spec.map_id _).symm)
    exact ⟨J, M, h, (IsOpenImmersion.lift_fac g p hrange).symm.trans hM⟩
  obtain ⟨J, M, h, rfl⟩ := key p hp
  obtain ⟨J', M', h', rfl⟩ := key q hq
  obtain rfl : M = M' := Matrix.ext fun a i => isEmptyElim i
  exact Grassmannian.point_eq_point M _ _ _ _ _ _

/-- There is one point at level zero. -/
theorem subsingleton_points_zero {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) : Subsingleton (self k ⟶ ρ.latticeAmbient 0 k) := by
  refine ⟨fun p q => Pi.hom_ext _ _ fun j => Over.OverMorphism.ext ?_⟩
  set P : Spec (CommRingCat.of k) ⟶ (latticeFactor k (ρ.Slots j 0)).left :=
    (p ≫ Pi.π _ j).left
  set Q : Spec (CommRingCat.of k) ⟶ (latticeFactor k (ρ.Slots j 0)).left :=
    (q ≫ Pi.π _ j).left
  let g : Fin (Fintype.card (ρ.Slots j 0) + 1) → Scheme.{u} :=
    fun d => (grassmannianScheme k (ρ.Slots j 0) d).left
  have hone : ∀ d : Fin (Fintype.card (ρ.Slots j 0) + 1), d = 0 := fun d => by
    have := d.2
    have h0 : Fintype.card (ρ.Slots j 0) = 0 := by simp
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  have : Unique (Fin (Fintype.card (ρ.Slots j 0) + 1)) := ⟨⟨0⟩, hone⟩
  let e : ∐ g ≅ g 0 :=
    { hom := Sigma.desc (fun d => eqToHom (by rw [hone d]))
      inv := Sigma.ι g 0
      hom_inv_id := by
        refine Sigma.hom_ext _ _ fun d => ?_
        obtain rfl : d = 0 := hone d
        erw [Sigma.ι_desc_assoc]
        simp
      inv_hom_id := by erw [Sigma.ι_desc]; rfl }
  have hstr : ∀ R : self k ⟶ latticeFactor k (ρ.Slots j 0),
      (R.left ≫ e.hom) ≫ Grassmannian.toBase k (ρ.Slots j 0) _ = 𝟙 _ := fun R => by
    have h := Over.w R
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ h)
    refine congrArg (R.left ≫ ·) ?_
    exact (Iso.eq_inv_comp e).1 (Sigma.ι_desc (f := g) (fun d => (grassmannianScheme k (ρ.Slots j 0) d.1).hom) 0).symm
  have : IsEmpty (ρ.Slots j 0) := ⟨fun x => x.down.2.elim0⟩
  have he := eq_of_isEmpty _ _ (hstr (p ≫ Pi.π _ j)) (hstr (q ≫ Pi.π _ j))
  exact (Iso.cancel_iso_hom_right _ _ e).1 he

/-- At a positive level a non-zero representation gives at least two points. -/
theorem not_subsingleton_points {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (j : Fin ρ.count) (hj : 0 < ρ.size j) {N : ℕ} (hN : 0 < N) :
    ¬ Subsingleton (self k ⟶ ρ.latticeAmbient N k) := by
  classical
  intro hs
  have point : ∀ (i : Fin ρ.count) (d : ℕ) (J : Fin d → ρ.Slots i N), Function.Injective J →
      (hd : d < Fintype.card (ρ.Slots i N) + 1) →
      ∃ p : self k ⟶ latticeFactor k (ρ.Slots i N), ∃ x, p.left.base x ∈
        Set.range (Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots i N) + 1) =>
          (grassmannianScheme k (ρ.Slots i N) d).left) ⟨d, hd⟩).base := by
    intro i d J hJ hd
    let M : Matrix (Fin d) (ρ.Slots i N) k := Matrix.of fun a x => if J a = x then 1 else 0
    have hM : M.submatrix id J = 1 := by
      ext a b
      simp [M, Matrix.one_apply, hJ.eq_iff]
    have h : IsUnit (M.submatrix id J).det := by rw [hM, Matrix.det_one]; exact isUnit_one
    refine ⟨Over.homMk (Grassmannian.chartPoint (k := k) M J h ≫ Sigma.ι
      (fun d : Fin (Fintype.card (ρ.Slots i N) + 1) =>
        (grassmannianScheme k (ρ.Slots i N) d).left) ⟨d, hd⟩) ?_, IsLocalRing.closedPoint k,
      ⟨_, rfl⟩⟩
    dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
    erw [Category.assoc, Sigma.ι_desc]
    exact (Grassmannian.point_toBase (k := k) (A := k) _ _ _ _).trans (by
      rw [Algebra.algebraMap_self]; exact Spec.map_id _)
  have zero : ∀ i, ∃ p : self k ⟶ latticeFactor k (ρ.Slots i N), ∃ x, p.left.base x ∈
      Set.range (Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots i N) + 1) =>
        (grassmannianScheme k (ρ.Slots i N) d).left) ⟨0, Nat.succ_pos _⟩).base := fun i =>
    point i 0 Fin.elim0 (fun a => a.elim0) _
  choose p x hx using zero
  have hcard : 1 < Fintype.card (ρ.Slots j N) + 1 := by
    have : 0 < ρ.size j * (2 * N) := Nat.mul_pos hj (by omega)
    simpa using this
  obtain ⟨q, y, hy⟩ := point j 1 (fun _ => ⟨⟨0, hj⟩, ⟨0, by omega⟩⟩)
    (fun a b _ => Subsingleton.elim a b) hcard
  have he : (Pi.lift p : self k ⟶ ρ.latticeAmbient N k) = Pi.lift (Function.update p j q) :=
    hs.elim _ _
  have hj' : p j = q := by
    have := congrArg (· ≫ Pi.π _ j) he
    simpa [MatrixRealisation.latticeAmbient, Pi.lift_π] using this
  have hx' := hx j
  rw [hj', show x j = y from Subsingleton.elim (α := PrimeSpectrum k) _ _] at hx'
  exact Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2
    (disjoint_opensRange_sigmaι (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
      (grassmannianScheme k (ρ.Slots j N) d).left) (⟨0, Nat.succ_pos _⟩ : Fin (Fintype.card (ρ.Slots j N) + 1))
      ⟨1, hcard⟩ (by simp))) hx' hy

/-- Every level has a point, the zero subspaces. -/
theorem nonempty_points {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) : Nonempty (self k ⟶ ρ.latticeAmbient N k) := by
  refine ⟨Pi.lift fun j => Over.homMk (Grassmannian.chartPoint (k := k)
    (0 : Matrix (Fin 0) (ρ.Slots j N) k) Fin.elim0 (by simp) ≫
    Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
      (grassmannianScheme k (ρ.Slots j N) d).left) ⟨0, Nat.succ_pos _⟩) ?_⟩
  dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
  erw [Category.assoc, Sigma.ι_desc]
  exact (Grassmannian.point_toBase (k := k) (A := k) _ _ _ _).trans (by
    rw [Algebra.algebraMap_self]; exact Spec.map_id _)

/-- Over a field a submodule is locally presented by `d` rows exactly when its quotient has
dimension `d`. -/
theorem isLocallyPresented_iff {K ι : Type u} [Field K] [Fintype ι] {d : ℕ}
    (W : Submodule K (ι → K)) :
    Grassmannian.IsLocallyPresented d W ↔ Module.finrank K ((ι → K) ⧸ W) = d := by
  refine ⟨fun h => ?_, fun h => Grassmannian.isLocallyPresented_of_quotient fun p => ?_⟩
  · have := h.quotient_properties.2.2 (IsLocalRing.closedPoint K)
    rwa [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply] at this
  · rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply]
    exact h

/-- The points of a factor over a field are the subspaces. -/
def factorPointsEquiv (K ι : Type u) [Field K] [Fintype ι] :
    (self K ⟶ latticeFactor K ι) ≃ Submodule K (ι → K) :=
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [Algebra.algebraMap_self]; exact Spec.map_id _
  have hdim : ∀ W : Submodule K (ι → K),
      Module.finrank K ((ι → K) ⧸ W) < Fintype.card ι + 1 := fun W =>
    Nat.lt_succ_of_le ((Submodule.finrank_quotient_le W).trans_eq (by simp))
  let e : (Σ d : Fin (Fintype.card ι + 1),
      {φ : Spec (CommRingCat.of K) ⟶ Grassmannian.scheme K ι d //
        φ ≫ Grassmannian.toBase K ι d = Spec.map (CommRingCat.ofHom (algebraMap K K))}) →
      (self K ⟶ latticeFactor K ι) := fun x =>
    Over.homMk (x.2.1 ≫ latticeFactorι K ι x.1)
      ((Category.assoc _ _ _).trans ((congrArg (x.2.1 ≫ ·) (latticeFactorι_hom K ι x.1)).trans
        (x.2.2.trans hid)))
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨d, φ⟩ ⟨d', φ'⟩ h
      have h' : φ.1 ≫ latticeFactorι K ι d = φ'.1 ≫ latticeFactorι K ι d' :=
        congrArg (fun f : self K ⟶ latticeFactor K ι => f.left) h
      obtain rfl : d = d' := latticeFactorι_eq K ι (z := φ.1 (IsLocalRing.closedPoint K))
        (z' := φ'.1 (IsLocalRing.closedPoint K))
        (congrArg (fun f : Spec (CommRingCat.of K) ⟶ (latticeFactor K ι).left =>
          f (IsLocalRing.closedPoint K)) h')
      obtain rfl : φ = φ' := Subtype.ext ((cancel_mono (latticeFactorι K ι d)).1 h')
      rfl
    · intro f
      obtain ⟨d, z, hz⟩ := exists_latticeFactorι K ι (f.left (IsLocalRing.closedPoint K))
      have hr : Set.range f.left ⊆ Set.range (latticeFactorι K ι d) := by
        rintro _ ⟨y, rfl⟩
        obtain rfl : y = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
        exact ⟨z, hz⟩
      refine ⟨⟨d, IsOpenImmersion.lift (latticeFactorι K ι d) f.left hr, ?_⟩, ?_⟩
      · rw [← latticeFactorι_hom K ι d, IsOpenImmersion.lift_fac_assoc, hid]
        exact Over.w f
      · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  (Equiv.ofBijective e he).symm.trans
    (Equiv.ofBijective (fun x => (Grassmannian.pointsEquiv K ι x.1 K x.2).1) ⟨by
      rintro ⟨d, φ⟩ ⟨d', φ'⟩ h
      have hd : ∀ (d : Fin (Fintype.card ι + 1)) φ,
          Module.finrank K ((ι → K) ⧸ (Grassmannian.pointsEquiv K ι d K φ).1) = d := fun d φ =>
        (isLocallyPresented_iff _).1 (Grassmannian.pointsEquiv K ι d K φ).2
      simp only at h
      obtain rfl : d = d' := Fin.ext ((hd d φ).symm.trans ((h ▸ hd d' φ' :)))
      obtain rfl : φ = φ' := (Grassmannian.pointsEquiv K ι d K).injective (Subtype.ext h)
      rfl,
    fun W => ⟨⟨⟨Module.finrank K ((ι → K) ⧸ W), hdim W⟩,
        (Grassmannian.pointsEquiv K ι _ K).symm ⟨W, (isLocallyPresented_iff W).2 rfl⟩⟩,
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩⟩)

/-- The points of a finite product are the families of points of its factors. -/
def piPointsEquiv {K : Type u} [CommRing K] {n : ℕ}
    (f : Fin n → Over (Spec (CommRingCat.of K))) : (self K ⟶ ∏ᶜ f) ≃ ∀ j, self K ⟶ f j where
  toFun p j := p ≫ Pi.π f j
  invFun p := Pi.lift p
  left_inv _ := Pi.hom_ext _ _ fun _ => Pi.lift_π _ _
  right_inv _ := funext fun _ => Pi.lift_π _ _

/-- Over a field the points of the ambient of level `N` are the tuples of subspaces of the spaces
with coordinates `t^{s - N} e_a`, `s < 2N`, of any dimensions. -/
theorem nonempty_points_equiv {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) :
    Nonempty ((self k ⟶ ρ.latticeAmbient N k) ≃
      ∀ j, Submodule k (ULift.{u} (Fin (ρ.size j) × Fin (2 * N)) → k)) :=
  ⟨(piPointsEquiv fun j : Fin ρ.count => latticeFactor k (ρ.Slots j N)).trans
    (Equiv.piCongrRight fun j => factorPointsEquiv k (ρ.Slots j N))⟩

/-- The matrix of multiplication by `t`, which takes `t^{s - N} e_a` to `t^{s + 1 - N} e_a`. -/
def shift (K : Type u) [CommRing K] (n N : ℕ) :
    Matrix (ULift.{u} (Fin n × Fin (2 * N))) (ULift.{u} (Fin n × Fin (2 * N))) K :=
  .of fun p q => if p.down.1 = q.down.1 ∧ p.down.2.1 = q.down.2.1 + 1 then 1 else 0

/-- **The functor of points.** The points with values in an algebra `R` are the families of direct
summands of the modules `R ^ (n j × 2N)`, naturally in `R`, and those that are stable under
multiplication by `t` are the points of a closed subscheme. -/
theorem exists_natural_points {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) (K : Type u) [CommRing K] :
    ∃ e : ∀ (R : Type u) [CommRing R] [Algebra K R],
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ ρ.latticeAmbient N K) ≃
          ∀ j, {L : Submodule R (ULift.{u} (Fin (ρ.size j) × Fin (2 * N)) → R) //
            Module.Projective R ((ULift.{u} (Fin (ρ.size j) × Fin (2 * N)) → R) ⧸ L)},
      (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
        [IsScalarTower K R S]
        (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ ρ.latticeAmbient N K)
        (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ ρ.latticeAmbient N K),
        y.left = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ x.left →
          ∀ j, (e S y j).1 = Grassmannian.extendSubmodule S (e R x j).1) ∧
      ∃ (Z : Over (Spec (CommRingCat.of K))) (i : Z ⟶ ρ.latticeAmbient N K),
        IsClosedImmersion i.left ∧ ∀ (R : Type u) [CommRing R] [Algebra K R]
          (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ ρ.latticeAmbient N K),
          (∃ h, h ≫ i = x) ↔ ∀ j, ∀ v ∈ (e R x j).1,
            (shift K (ρ.size j) N).map (algebraMap K R) *ᵥ v ∈ (e R x j).1 := by
  refine ⟨fun R _ _ => summandsEquiv ρ N, fun R S _ _ _ _ _ _ x y h j => ?_,
    exists_isClosedImmersion_stable ρ N fun j => shift K (ρ.size j) N⟩
  obtain rfl : y = algebraPointMap K R S ≫ x := Over.OverMorphism.ext h
  exact summandsEquiv_map x S j

section Stable

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (N : ℕ)
  (K : Type u) [CommRing K]

/-- The points of the ambient with values in an algebra. -/
def PointsIn (R : Type u) [CommRing R] [Algebra K R] : Type u :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶ ρ.latticeAmbient N K

/-- The families of direct summands of the modules `R ^ (n j × 2N)`. -/
def Summands (R : Type u) [CommRing R] : Type u :=
  ∀ j, {L : Submodule R (ULift.{u} (Fin (ρ.size j) × Fin (2 * N)) → R) //
    Module.Projective R ((ULift.{u} (Fin (ρ.size j) × Fin (2 * N)) → R) ⧸ L)}

variable {ρ N K}

/-- Multiplication by `t` maps each direct summand to itself. -/
def Summands.IsStable {R : Type u} [CommRing R] (L : Summands ρ N R) : Prop :=
  ∀ j, ∀ v ∈ (L j).1, shift R (ρ.size j) N *ᵥ v ∈ (L j).1

/-- The summands of the image of a point are those of the point with the scalars extended. -/
def IsNatural (e : ∀ (R : Type u) [CommRing R] [Algebra K R], PointsIn ρ N K R ≃ Summands ρ N R) :
    Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] (x : PointsIn ρ N K R) (y : PointsIn ρ N K S),
    y.left = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ x.left →
      ∀ j, (e S y j).1 = Grassmannian.extendSubmodule S (e R x j).1

variable (ρ N K)

/-- So a closed subscheme has as its points the direct summands that `t` maps to themselves. -/
theorem exists_isClosedImmersion_isStable :
    ∃ e : ∀ (R : Type u) [CommRing R] [Algebra K R], PointsIn ρ N K R ≃ Summands ρ N R,
      IsNatural e ∧ ∃ (Z : Over (Spec (CommRingCat.of K))) (i : Z ⟶ ρ.latticeAmbient N K),
        IsClosedImmersion i.left ∧ ∀ (R : Type u) [CommRing R] [Algebra K R] (x : PointsIn ρ N K R),
          (∃ h, h ≫ i = x) ↔ (e R x).IsStable := by
  obtain ⟨e, he, Z, i, hi, h⟩ := exists_natural_points ρ N K
  refine ⟨e, he, Z, i, hi, fun R _ _ x => (h R x).trans (forall₃_congr fun j v _ => ?_)⟩
  have hs : (shift K (ρ.size j) N).map (algebraMap K R) = shift R (ρ.size j) N := by
    ext p q
    simp only [shift, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [hs]
  rfl

end Stable

/-- A factor is the disjoint union of the Grassmannians of all dimensions. -/
def latticeFactorIso (K ι : Type u) [CommRing K] [Fintype ι] :
    latticeFactor K ι ≅ ∐ fun d : Fin (Fintype.card ι + 1) => grassmannianScheme K ι d :=
  let f := fun d : Fin (Fintype.card ι + 1) => grassmannianScheme K ι d
  (Over.isoMk (PreservesCoproduct.iso (Over.forget _) f) <| (Iso.eq_inv_comp _).1 <|
    Sigma.hom_ext _ _ fun d => (Sigma.ι_desc _ _).trans <| (Over.w (Sigma.ι f d)).symm.trans <|
      (congrArg (· ≫ (∐ f).hom) (ι_comp_sigmaComparison (Over.forget _) f d).symm).trans
        (Category.assoc _ _ _)).symm

/-- **One representation** gives the Grassmannians of the subspaces of `t⁻ᴺ Λ₀ / tᴺ Λ₀` of all
dimensions. -/
theorem nonempty_iso_of_unique {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) [Unique (Fin ρ.count)] (N : ℕ) (K : Type u) [CommRing K] :
    Nonempty (ρ.latticeAmbient N K ≅
      ∐ fun d : Fin (Fintype.card (ULift.{u} (Fin (ρ.size default) × Fin (2 * N))) + 1) =>
        grassmannianScheme K (ULift.{u} (Fin (ρ.size default) × Fin (2 * N))) d) :=
  ⟨productUniqueIso _ ≪≫ latticeFactorIso K _⟩

/-- **A family of representations** gives a closed subscheme of the ambient of their direct sum
`σ`, which is one faithful representation, and every loop has the same point in both. -/
theorem exists_isClosedImmersion_sum {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) :
    ∃ (σ : MatrixRealisation k H) (e : ∀ i, (Σ j, Fin (ρ.size j)) ≃ Fin (σ.size i)),
      σ.count = 1 ∧ (∀ i j a b, σ.coeff i (e i ⟨j, a⟩) (e i ⟨j, b⟩) = ρ.coeff j a b) ∧
      (∀ i j j' a b, j ≠ j' → σ.coeff i (e i ⟨j, a⟩) (e i ⟨j', b⟩) = 0) ∧
      ∃ f : ρ.latticeAmbient N k ⟶ σ.latticeAmbient N k, IsClosedImmersion f.left ∧
        ∀ (L : Type u) [Field L] [Algebra k L] (g : LoopGroup k H L),
          ρ.loopPoint N g ≫ f = σ.loopPoint N g :=
  ⟨directSum ρ, fun _ => finSigmaFinEquiv, rfl, fun _ => sumCoeff_same ρ,
    fun _ _ _ a b h => sumCoeff_ne ρ h a b, exists_isClosedImmersion_directSum ρ N⟩

/-- The ambient is projective over the base. -/
theorem isProjectiveOver {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) {K : Type u} [CommRing K]
    (q : ρ.latticeAmbient N K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) : IsProjectiveOver q :=
  isProjectiveOver_latticeAmbient ρ N q

/-- The ambient over a field is smooth. -/
theorem smooth {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (N : ℕ) (K : Type u) [Field K] :
    Smooth (ρ.latticeAmbient N K).hom :=
  ρ.smooth_latticeAmbient N K

/-- A plane over the field with two elements has five subspaces. -/
theorem card_submodule_plane (ι : Type) [Fintype ι] (h : Fintype.card ι = 2) :
    Nat.card (Submodule (ZMod 2) (ι → ZMod 2)) = 5 := by
  classical
  let e := Fintype.equivFinOfCardEq h
  let E : Submodule (ZMod 2) (ι → ZMod 2) ≃ {s : Finset (Fin 2 → ZMod 2) //
      0 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s} :=
    (Submodule.orderIsoMapComap (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm)).toEquiv.trans
    { toFun L := ⟨(L : Set (Fin 2 → ZMod 2)).toFinset, by simp,
        by simpa using fun a ha b hb => L.add_mem ha hb⟩
      invFun s :=
        { carrier := s.1
          zero_mem' := s.2.1
          add_mem' := fun ha hb => s.2.2 _ ha _ hb
          smul_mem' := fun c a ha => by
            obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
            · simpa using s.2.1
            · simpa using ha }
      left_inv L := by ext; simp
      right_inv s := by ext; simp }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card]
  decide

/-- **A value.** For `m` characters over the field with two elements the ambient of level one has
`5 ^ m` points. -/
theorem card_points_characters {H : Type} [CommRing H] [HopfAlgebra (ZMod 2) H]
    (ρ : MatrixRealisation (ZMod 2) H) (h : ∀ j, ρ.size j = 1) :
    Nat.card (self (ZMod 2) ⟶ ρ.latticeAmbient 1 (ZMod 2)) = 5 ^ ρ.count := by
  obtain ⟨e⟩ := nonempty_points_equiv ρ 1
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_congr rfl fun j _ => card_submodule_plane _
    (by simp [h]), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end LanglandsStatement.Satake.LatticeAmbientTests

end
