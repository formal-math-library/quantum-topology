import Canon.ClassicalLanglands.GrassmannianOrbit.Proofs
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SemiInfiniteClauses

/-!
# The colimit topology on the points of the affine Grassmannian

The closed sets of `AlgebraicGeometry.zariskiTopologyPoints` are the points of closed subfunctors. On
an ind-scheme there can be more closed sets in the colimit topology, where a set is closed if it meets
every scheme of finite type in a closed set. The closures of the Schubert cells and of the
semi-infinite orbits are the same in both topologies.

## Main definitions

* `AlgebraicGeometry.IsIndClosedPoints s`: the set `s` is closed in the colimit topology.
* `AlgebraicGeometry.indTopologyPoints F`: the colimit topology.

## Main results

* `AlgebraicGeometry.isIndClosedPoints_iff_forall`, `AlgebraicGeometry.isIndClosedPoints_iff_zeroLocus`:
  this is the colimit of the Zariski topologies of the affine schemes of finite type.
* `HopfAlgebra.BorelTorus.schubertCells_semiInfiniteOrbits_indTopologyPoints`: the theorem on Schubert
  cells and semi-infinite orbits holds in the colimit topology.
* `HopfAlgebra.BorelTorus.induced_indTopologyPoints_eq`: both topologies agree on the closures of the
  Schubert cells.
-/

noncomputable section

open CategoryTheory PowerSeries Topology

universe u w

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type w}

/-- The set `s` of `k`-points of `F` is closed in the colimit topology: for every map to `F` from the
spectrum of a finitely generated `k`-algebra, the points that go to `s` are the zeros of an ideal. -/
def IsIndClosedPoints (s : Set (F.obj (CommAlgCat.of k k))) : Prop :=
  ∀ (R : CommAlgCat.{u} k) [Algebra.FiniteType k R] (x : F.obj R), ∃ I : Ideal R,
    ∀ φ : R ⟶ CommAlgCat.of k k, F.map φ x ∈ s ↔ ∀ a ∈ I, φ a = 0

/-- The points of a closed subfunctor are closed in the colimit topology. -/
theorem IsClosedSubfunctor.isIndClosedPoints {Z : Subfunctor F} (hZ : IsClosedSubfunctor Z) :
    IsIndClosedPoints (Z.obj (CommAlgCat.of k k)) :=
  fun R _ x ↦ (hZ R x).imp fun _ h ↦ h _

variable (F) in
/-- The colimit topology on the `k`-points of `F`, for a domain `k`. If `F` is a union of subfunctors, a
set is closed if and only if its part in each of them is (`isIndClosedPoints_iff_forall`), and on the
points of an affine scheme of finite type the closed sets are the zeros of ideals
(`isIndClosedPoints_iff_zeroLocus`). -/
@[implicit_reducible]
def indTopologyPoints [IsDomain k] : TopologicalSpace (F.obj (CommAlgCat.of k k)) :=
  TopologicalSpace.ofClosed {s | IsIndClosedPoints s}
    (fun R _ x ↦ ⟨⊤, fun φ ↦ iff_of_false (Set.notMem_empty _) fun h ↦
      one_ne_zero ((map_one φ.hom).symm.trans (h 1 trivial))⟩)
    (fun A hA R _ x ↦ by
      choose I hI using fun s : A ↦ hA s.2 R x
      refine ⟨⨆ s, I s, fun φ ↦ ⟨fun h a ha ↦ ?_, fun h s hs ↦ (hI ⟨s, hs⟩ φ).2 fun a ha ↦
        h a (Submodule.mem_iSup_of_mem (p := I) ⟨s, hs⟩ ha)⟩⟩
      have : ⨆ s, I s ≤ RingHom.ker φ.hom := iSup_le fun s b hb ↦ (hI s φ).1 (h s.1 s.2) b hb
      exact this ha)
    (fun s hs t ht R _ x ↦ by
      obtain ⟨I, hI⟩ := hs R x
      obtain ⟨J, hJ⟩ := ht R x
      refine ⟨I * J, fun φ ↦ (or_congr (hI φ) (hJ φ)).trans ?_⟩
      have : (RingHom.ker φ.hom).IsPrime := RingHom.ker_isPrime φ.hom
      exact (Ideal.IsPrime.mul_le (P := RingHom.ker φ.hom) this).symm)

theorem isClosed_indTopologyPoints_iff [IsDomain k] {s : Set (F.obj (CommAlgCat.of k k))} :
    IsClosed[indTopologyPoints F] s ↔ IsIndClosedPoints s := by
  rw [← @isOpen_compl_iff _ _ (indTopologyPoints F)]
  show sᶜᶜ ∈ _ ↔ _
  rw [compl_compl]
  rfl

variable (F) in
/-- The colimit topology has at least the closed sets of the Zariski topology. -/
theorem indTopologyPoints_le [IsDomain k] : indTopologyPoints F ≤ zariskiTopologyPoints F :=
  TopologicalSpace.le_def.2 fun s hs ↦ by
    obtain ⟨Z, hZ, e⟩ := isClosed_zariskiTopologyPoints_iff.1
      (@isClosed_compl_iff _ (zariskiTopologyPoints F) s |>.2 hs)
    exact (@isClosed_compl_iff _ (indTopologyPoints F) s).1
      (isClosed_indTopologyPoints_iff.2 (e ▸ hZ.isIndClosedPoints))

variable {s : Set (F.obj (CommAlgCat.of k k))}

/-- Let `F` be the union of subfunctors `Z i`: every point of `F` in a finitely generated algebra
lies in one of them. Then a set of `k`-points of `F` is closed in the colimit topology, if and only
if its part in every `Z i` is closed. -/
theorem isIndClosedPoints_iff_forall {ι : Type*} (Z : ι → Subfunctor F)
    (hZ : ∀ (R : CommAlgCat.{u} k) [Algebra.FiniteType k R] (x : F.obj R), ∃ i, x ∈ (Z i).obj R) :
    IsIndClosedPoints s ↔
      ∀ i, IsIndClosedPoints (F := (Z i).toFunctor) {z | z.1 ∈ s} := by
  refine ⟨fun h i R _ x => h R x.1, fun h R _ x => ?_⟩
  obtain ⟨i, hi⟩ := hZ R x
  exact h i R ⟨x, hi⟩

/-- On the points of an affine scheme of finite type, the closed sets are the zero sets of ideals. -/
theorem isIndClosedPoints_iff_zeroLocus {A : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    (e : F.CorepresentableBy A) : IsIndClosedPoints s ↔
      ∃ J : Ideal A, ∀ φ : A ⟶ CommAlgCat.of k k, e.homEquiv φ ∈ s ↔ ∀ a ∈ J, φ a = 0 := by
  constructor
  · intro h
    obtain ⟨J, hJ⟩ := h A (e.homEquiv (𝟙 A))
    refine ⟨J, fun φ => ?_⟩
    rw [← hJ, ← e.homEquiv_comp, Category.id_comp]
  · rintro ⟨J, hJ⟩ R _ x
    obtain ⟨f, rfl⟩ := e.homEquiv.surjective x
    refine ⟨J.map f.hom, fun φ => ?_⟩
    rw [← e.homEquiv_comp, hJ]
    exact ⟨fun h a ha => (Ideal.map_le_iff_le_comap.2 fun b hb => h b hb :
      J.map f.hom ≤ RingHom.ker φ.hom) ha, fun h a ha => h _ (Ideal.mem_map_of_mem _ ha)⟩

end AlgebraicGeometry

open AlgebraicGeometry (LoopGroup loopQuotient loopQuotientPoint IsIndClosedPoints
  indTopologyPoints isClosed_indTopologyPoints_iff zariskiTopologyPoints indTopologyPoints_le
  loopQuotientPoint_ground_eq_iff loopQuotientPoint_ground_surjective)
open scoped Matrix

namespace HopfAlgebra.WeightRep

section Chart

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

variable [IsAlgClosed k] [Algebra.Smooth k H]
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
  {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
include hgen hμ

/-- **A closed set on a chart.**  The matrices with the identity in given columns whose kernel is the
window of a loop in a set that is closed in the colimit topology are the zeros of an ideal. -/
theorem exists_ideal_chart_of_isIndClosedPoints (hs : IsIndClosedPoints s) {N d : ℕ}
    {J : Fin d → Fin n × Fin (2 * N)} (hJ : Function.Injective J) :
    ∃ 𝔞 : Ideal (MvPolynomial (Fin d × (Fin n × Fin (2 * N))) k),
      ∀ M : Matrix (Fin d) (Fin n × Fin (2 * N)) k, M.submatrix id J = 1 →
        ((∃ g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s ∧
            LaurentSeries.InBand N (V.lattice g) ∧
            LaurentSeries.bandWindow N (V.lattice g) = LinearMap.ker M.mulVecLin) ↔
          ∀ f ∈ 𝔞, MvPolynomial.eval (fun q => M q.1 q.2) f = 0) := by
  obtain ⟨e, he⟩ := (V.matrixModel hgen hμ).exists_loopQuotient_iso
  let R := MvPolynomial (Fin d × (Fin n × Fin (2 * N))) k
  let σ : ULift.{u} (Fin (2 * N)) × Fin n ≃ Fin n × Fin (2 * N) :=
    (Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr Equiv.ulift)
  let A : Matrix (Fin d) (ULift.{u} (Fin (2 * N)) × Fin n) R :=
    (Grassmannian.chartGenericMatrix J).submatrix id σ
  have hA : A.submatrix id (σ.symm ∘ J) = 1 := by
    rw [← Grassmannian.chartGenericMatrix_submatrix (k := k) hJ]
    ext a b
    simp [A]
  obtain ⟨S, hS⟩ := Grassmannian.exists_rightInverse (M := A) (J := σ.symm ∘ J)
    (by rw [hA, Matrix.det_one]; exact isUnit_one)
  have : Module.Projective R
      ((ULift.{u} (Fin (2 * N)) × Fin n → R) ⧸ LinearMap.ker A.mulVecLin) :=
    .of_equiv (A.mulVecLin.quotKerEquivOfSurjective fun w =>
      ⟨S.mulVec w, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩).symm
  obtain ⟨I, hI⟩ := DiscBand.exists_ideal_isBandCoords (R := R) (N := N) hμ V.isComatrix
    (LinearMap.ker A.mulVecLin)
  obtain ⟨Λ, hband, hfr, hadm, hcoords⟩ := (hI (R ⧸ I)).2 (by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
  let x : (V.matrixModel hgen hμ).latticeFunctor.obj (CommAlgCat.of k (R ⧸ I)) := ⟨Λ, hfr, hadm⟩
  let y := e.inv.app (CommAlgCat.of k (R ⧸ I)) (ULift.up x)
  have : Algebra.FiniteType k (CommAlgCat.of k (R ⧸ I)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  obtain ⟨J₀, hJ₀⟩ := hs _ y
  refine ⟨J₀.comap (Ideal.Quotient.mk I), fun M hM => ?_⟩
  let φ : R →ₐ[k] k := MvPolynomial.aeval fun q => M q.1 q.2
  let : Algebra R k := φ.toRingHom.toAlgebra
  have : IsScalarTower k R k := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have hφ : ∀ f : R, φ f = MvPolynomial.eval (fun q => M q.1 q.2) f := fun f => rfl
  have hext : Grassmannian.extendSubmodule k (LinearMap.ker A.mulVecLin) =
      LinearMap.ker (M.submatrix id σ).mulVecLin := by
    rw [Grassmannian.extendSubmodule_ker hS]
    congr 2
    rw [← Matrix.submatrix_map]
    exact congrArg (fun B : Matrix _ _ k => B.submatrix id σ)
      (Grassmannian.chartGenericMatrix_map hJ hM)
  have hwin : ∀ g, DiscBand.bandCoords k N (pointLattice k⟦X⟧ V.c g.1.ofConv) =
        LinearMap.ker (M.submatrix id σ).mulVecLin ↔
      LaurentSeries.bandWindow N (V.lattice g) = LinearMap.ker M.mulVecLin := by
    intro g
    simp only [SetLike.ext_iff, V.mem_bandCoords_pointLattice_iff, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv, Function.comp_id]
    refine ⟨fun h w => ?_, fun h v => h _⟩
    have h' := h (w ∘ σ)
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h'
  -- the point over the quotient at a zero of `I`
  have key : ∀ hle : ∀ a ∈ I, φ a = 0,
      let ψ : CommAlgCat.of k (R ⧸ I) ⟶ CommAlgCat.of k k :=
        CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ hle)
      InBand (PowerSeries.X : k⟦X⟧) N ((V.matrixModel hgen hμ).latticeFunctor.map ψ x).1 ∧
        DiscBand.bandCoords k N ((V.matrixModel hgen hμ).latticeFunctor.map ψ x).1 =
          LinearMap.ker (M.submatrix id σ).mulVecLin ∧
        ∀ g, (loopQuotient k H).map ψ y = loopQuotientPoint k H (CommAlgCat.of k k) g ↔
          ((V.matrixModel hgen hμ).latticeFunctor.map ψ x).1 =
            pointLattice k⟦X⟧ V.c g.1.ofConv := by
    intro hle ψ
    refine ⟨(V.matrixModel hgen hμ).inBand_map ψ hband, ?_, fun g => ?_⟩
    · let : Algebra (R ⧸ I) k := ψ.hom.toRingHom.toAlgebra
      have : IsScalarTower k (R ⧸ I) k := .of_algebraMap_eq fun c => (ψ.hom.commutes c).symm
      have : IsScalarTower R (R ⧸ I) k := .of_algebraMap_eq fun r => rfl
      rw [← hext, ← Grassmannian.extendSubmodule_extendSubmodule (B := R ⧸ I) k
        (LinearMap.ker A.mulVecLin), ← hcoords, ← DiscBand.bandCoords_mapLattice (k := k) hband]
      rfl
    · have hy : e.hom.app (CommAlgCat.of k k) ((loopQuotient k H).map ψ y) =
          ULift.up ((V.matrixModel hgen hμ).latticeFunctor.map ψ x) := by
        refine (NatTrans.naturality_apply e.hom ψ y).trans
          ((congrArg _ (?_ : e.hom.app _ y = ULift.up x)).trans rfl)
        exact (e.app _).toEquiv.apply_symm_apply _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, he] at hy
        exact (congrArg (fun z => z.down.1) hy).symm
      · refine (e.app (CommAlgCat.of k k)).toEquiv.injective ?_
        refine hy.trans ((congrArg ULift.up (Subtype.ext ?_)).trans (he _ g).symm)
        exact h
  constructor
  · rintro ⟨g, hgW, hgb, hgw⟩ f hf
    have hband' := V.inBand_pointLattice_iff.2 hgb
    have hle : ∀ a ∈ I, φ a = 0 := fun a ha => (hI k).1 ⟨_, hband',
      isFrameLattice_pointLattice V.isComatrix _, isAdmissible_pointLattice V.isComatrix _,
      ((hwin g).2 hgw).trans hext.symm⟩ ha
    obtain ⟨hb, hc, hiff⟩ := key hle
    have hmap := (hJ₀ _).1 ((hiff g).2
      (DiscBand.bandCoords_injective hb hband' (hc.trans ((hwin g).2 hgw).symm)) ▸ hgW) _ hf
    exact (hφ f).symm.trans hmap
  · intro hf
    have hle : ∀ a ∈ I, φ a = 0 := fun a ha => (hφ a).trans (hf a (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact J₀.zero_mem))
    obtain ⟨hb, hc, hiff⟩ := key hle
    have hmem := (hJ₀ (CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ hle))).2 fun a ha => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (hφ r).trans (hf r ha)
    obtain ⟨g, hg⟩ := loopQuotientPoint_ground_surjective
      ((loopQuotient k H).map (CommAlgCat.ofHom (Ideal.Quotient.liftₐ I φ hle)) y)
    have heq := (hiff g).1 hg.symm
    rw [heq] at hb hc
    exact ⟨g, hg ▸ hmem, V.inBand_pointLattice_iff.1 hb, (hwin g).1 hc⟩

end Chart

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

open LaurentSeries (windowFamily mem_windowFamily_iff window_injective isClosed_windowFamily)
open Grassmannian (coordinateMatrix)

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

/-- **A set that is closed in the colimit topology gives an ind-closed set of loops.** -/
theorem isIndClosed_preimage_of_isIndClosedPoints (b : D.P.Base)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hs : IsIndClosedPoints s) :
    V.IsIndClosed
      {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s} := by
  refine ⟨fun g hg c hc => ?_, fun N₀ e => ⟨N₀, e, fun g hg => hg.2, fun N d hN hd _ => ?_⟩⟩
  · rw [Set.mem_ofPred_eq,
      ← (loopQuotientPoint_ground_eq_iff (g := g) (g' := g * c)).2 (by simpa using hc)]
    exact hg
  choose 𝔞 h𝔞 using fun (J : Fin d → Fin n × Fin (2 * N)) (hJ : Function.Injective J) =>
    V.exists_ideal_chart_of_isIndClosedPoints hgen hμ hs hJ
  let C : Set ((Fin d → Fin n × Fin (2 * N)) → k) := {v | ∀ J hJ, ∀ f ∈ 𝔞 J hJ,
    v J ≠ 0 → MvPolynomial.eval (fun q => coordinateMatrix v J q.1 q.2) f = 0}
  have hCc : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun f =>
      isClosed_iInter fun _ => Grassmannian.isClosed_setOf_eval_coordinateMatrix J f
  have hC : AffineVariety.IsCone C := fun c v hv J hJ f hf hne => by
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hne
    rw [Grassmannian.coordinateMatrix_smul hne.1]
    exact hv J hJ f hf hne.2
  convert (isClosed_windowFamily (k := k) n N N₀ d).inter
    (AffineVariety.isClosed_pointsOf hCc hC) using 1
  ext p
  constructor
  · rintro ⟨_, ⟨g, ⟨hg, hb⟩, rfl⟩, rfl⟩
    refine ⟨⟨_, V.window_mem_windowFamily b hN hd hb, rfl⟩, fun J hJ f hf hv => ?_⟩
    obtain ⟨M, hM⟩ := Grassmannian.exists_presents (V.finrank_of_mem_band b hN hd hb)
    obtain ⟨a, ha⟩ := Grassmannian.exists_rep_pluckerPoint hM
    rw [ha, Units.smul_def] at hv ⊢
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hv
    rw [Grassmannian.coordinateMatrix_smul a.ne_zero]
    obtain ⟨hM', hid⟩ := hM.coordinateMatrix_minors hv.2
    exact (h𝔞 J hJ _ hid).1 ⟨g, hg, hb.1.mono hN, hM'.eq_ker⟩ f hf
  · rintro ⟨⟨W', hW', rfl⟩, hp⟩
    obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := (mem_windowFamily_iff hN).1 hW'
    obtain ⟨M, hM⟩ := Grassmannian.exists_presents hΛd
    obtain ⟨a, ha⟩ := Grassmannian.exists_rep_pluckerPoint hM
    obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
    obtain ⟨hM', hid⟩ := hM.coordinateMatrix_minors hJ.ne_zero
    have hinj : Function.Injective J := fun c c' hcc => by
      by_contra hne
      have h := congrFun (congrFun hid c) c'
      rw [Matrix.submatrix_apply, ← hcc, Matrix.one_apply_ne hne] at h
      have h' := congrFun (congrFun hid c) c
      rw [Matrix.submatrix_apply, h, Matrix.one_apply_eq] at h'
      exact zero_ne_one h'
    obtain ⟨g, hg, hgb, hgw⟩ := (h𝔞 J hinj _ hid).2 fun f hf => by
      have h := hp J hinj f hf
      rw [ha, Units.smul_def, Grassmannian.coordinateMatrix_smul a.ne_zero] at h
      exact h (mul_ne_zero a.ne_zero hJ.ne_zero)
    have hΛg : V.lattice g = Λ :=
      window_injective hgb (hΛ.mono hN) (hgw.trans hM'.eq_ker.symm)
    have hdeg := V.finrank_window_lattice b hgb
    rw [hΛg, hΛd] at hdeg
    exact ⟨_, ⟨g, ⟨hg, hΛg ▸ hΛ, by linarith⟩, rfl⟩, by simp only [hΛg]⟩

end HopfAlgebra.WeightRep

namespace HopfAlgebra.BorelTorus

/-- **The closure of a semi-infinite orbit in the colimit topology** of the affine Grassmannian is the
union of the orbits below it. So the clause of `schubertCells_semiInfiniteOrbits` on these closures
also holds in this topology. -/
theorem closure_semiInfiniteOrbit_indTopologyPoints {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : BorelTorus k H X) (l : X →+ ℤ) :
    closure[indTopologyPoints (loopQuotient k H)] (P.semiInfiniteOrbit l) =
      ⋃ n ∈ {n | P.DominanceLE n l}, P.semiInfiniteOrbit n := by
  have := hG.1
  have := hG.2
  have h := ((schubertCells_semiInfiniteOrbits_proved hG P).2.2.1 l).2
  refine subset_antisymm ?_ ?_
  · rw [← h]
    exact @closure_minimal _ (indTopologyPoints _) _ _ (@subset_closure _ (zariskiTopologyPoints _) _)
      (IsClosed.mono (@isClosed_closure _ (zariskiTopologyPoints _) _) (indTopologyPoints_le _))
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  simp only [semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad, dominanceLE_iff hev hbrd hpos]
  have hC := isClosed_indTopologyPoints_iff.1 (@isClosed_closure _ (indTopologyPoints _)
    (loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b l))
  have h' := V.semiOrbitLE_subset b (V.isIndClosed_preimage_of_isIndClosedPoints b hgen hμ hC)
    (Set.image_subset_iff.1 (@subset_closure _ (indTopologyPoints _) _))
  rintro _ hx
  obtain ⟨m, hm, g, hg, rfl⟩ := Set.mem_iUnion₂.1 hx
  exact h' (by simpa [CellDatum.semiOrbitLE] using ⟨m, hm, hg⟩)

section Bounded

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (hG : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

include hG

/-- A set that is closed in the colimit topology meets the closure of `Gr^m` in a set that is closed
in the Zariski topology. -/
theorem isClosed_inter_closure_arcOrbit {m : X →+ ℤ} (hm : P.IsDominant m)
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hs : IsIndClosedPoints s) :
    IsClosed[zariskiTopologyPoints (loopQuotient k H)]
      (s ∩ closure[zariskiTopologyPoints (loopQuotient k H)] (P.arcOrbit m)) := by
  let := zariskiTopologyPoints (loopQuotient k H)
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  have hdom := (isDominant_iff hev hpos).1 hm
  have himg : closure (P.arcOrbit m) =
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.schubertUnion b m := by
    rw [arcOrbit_eq_image_arcCell hev htor, V.closure_image_arcCell b hsurj hdom hgen hμ]
  obtain ⟨N, hband, -, -, -⟩ := V.exists_closure_points_unipotentCell b hsurj hdom
  have h := (V.isClosed_image_inter_of_isIndClosed b
    (V.isIndClosed_preimage_of_isIndClosedPoints b hgen hμ hs) N).inter
      (isClosed_closure (s := P.arcOrbit m))
  convert h using 1
  refine Set.ext fun x ↦ and_congr_left fun hx ↦ ⟨fun hxs ↦ ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := himg.le hx
    exact ⟨g, ⟨hxs, (hband hg).1⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact hg.1

/-- The closure of `Gr^m` is the same in both topologies. -/
theorem closure_arcOrbit_indTopologyPoints {m : X →+ ℤ} (hm : P.IsDominant m) :
    closure[indTopologyPoints (loopQuotient k H)] (P.arcOrbit m) =
      closure[zariskiTopologyPoints (loopQuotient k H)] (P.arcOrbit m) := by
  refine subset_antisymm (@closure_minimal _ (indTopologyPoints _) _ _
    (@subset_closure _ (zariskiTopologyPoints _) _)
      (IsClosed.mono (@isClosed_closure _ (zariskiTopologyPoints _) _) (indTopologyPoints_le _))) ?_
  exact (@closure_minimal _ (zariskiTopologyPoints _) _ _ (Set.subset_inter
    (@subset_closure _ (indTopologyPoints _) _) (@subset_closure _ (zariskiTopologyPoints _) _))
      (P.isClosed_inter_closure_arcOrbit hG hm (isClosed_indTopologyPoints_iff.1
        (@isClosed_closure _ (indTopologyPoints _) _)))).trans Set.inter_subset_left

/-- Both topologies agree on the subsets of the closure of `Gr^m`. -/
theorem induced_indTopologyPoints_eq {m : X →+ ℤ} (hm : P.IsDominant m)
    {T : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hT : T ⊆ closure[zariskiTopologyPoints (loopQuotient k H)] (P.arcOrbit m)) :
    TopologicalSpace.induced (Subtype.val : T → _) (indTopologyPoints (loopQuotient k H)) =
      TopologicalSpace.induced Subtype.val (zariskiTopologyPoints (loopQuotient k H)) := by
  refine le_antisymm (induced_mono (indTopologyPoints_le _)) (TopologicalSpace.le_def.2 ?_)
  rintro _ ⟨U, hU, rfl⟩
  have h := P.isClosed_inter_closure_arcOrbit hG hm
    (isClosed_indTopologyPoints_iff.1 ((@isClosed_compl_iff _ (indTopologyPoints _) U).2 hU))
  refine ⟨_, (@isOpen_compl_iff _ _ (zariskiTopologyPoints _)).2 h, Set.ext fun x ↦ ?_⟩
  simp [hT x.2]

end Bounded

open AlgebraicGeometry in
/-- **Schubert cells and semi-infinite orbits in the colimit topology**: all claims of
`schubertCells_semiInfiniteOrbits` also hold if the affine Grassmannian has this topology. -/
theorem schubertCells_semiInfiniteOrbits_indTopologyPoints {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : BorelTorus k H X) :
    letI := indTopologyPoints (loopQuotient k H)
    (∀ x : (loopQuotient k H).obj (CommAlgCat.of k k),
      ∃! m : X →+ ℤ, P.IsDominant m ∧ x ∈ P.arcOrbit m) ∧
    (∀ m : X →+ ℤ, P.IsDominant m →
      (∃ (Y : Over (Spec (CommRingCat.of k)))
          (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
            (pointsClosure (loopQuotient k H) (P.arcOrbit m)).toFunctor)
          (U : Y.left.Opens) (d : ℕ),
        IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 _)) ∧
        (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k k),
          Set.range z.left ⊆ U ↔
            (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit m) ∧
        (d : ℤ) = m P.twoRho ∧ SmoothOfRelativeDimension d (U.ι ≫ Y.hom)) ∧
      closure (P.arcOrbit m) = ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n) ∧
    (∀ l : X →+ ℤ, IsLocallyClosed (P.semiInfiniteOrbit l) ∧
      closure (P.semiInfiniteOrbit l) = ⋃ n ∈ {n | P.DominanceLE n l}, P.semiInfiniteOrbit n) ∧
    (∀ l m : X →+ ℤ, P.IsDominant m →
      ((P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)).Nonempty ↔
        P.grassmannianPoint l ∈ closure (P.arcOrbit m)) ∧
      (P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
        ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
          ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
            pointsDimension (loopQuotient k H) (Subtype.val '' C) = d)) := by
  have h := schubertCells_semiInfiniteOrbits_proved hG P
  have hcl {m : X →+ ℤ} (hm : P.IsDominant m) := P.closure_arcOrbit_indTopologyPoints hG hm
  refine ⟨h.1, fun m hm ↦ ⟨(h.2.1 m hm).1, (hcl hm).trans (h.2.1 m hm).2⟩, fun l ↦
    ⟨?_, P.closure_semiInfiniteOrbit_indTopologyPoints hG l⟩, fun l m hm ↦ ?_⟩
  · obtain ⟨U, Z, hU, hZ, e⟩ := (h.2.2.1 l).1
    exact ⟨U, Z, indTopologyPoints_le _ _ hU, IsClosed.mono hZ (indTopologyPoints_le _), e⟩
  · have h' := h.2.2.2 l m hm
    rw [hcl hm]
    refine ⟨h'.1, fun hl ↦ ?_⟩
    obtain ⟨d, hd, hC⟩ := h'.2 hl
    refine ⟨d, hd, fun C hC' ↦ hC C ?_⟩
    have e := P.induced_indTopologyPoints_eq hG hm
      (T := P.semiInfiniteOrbit l ∩ closure[zariskiTopologyPoints (loopQuotient k H)] (P.arcOrbit m))
      Set.inter_subset_right
    exact (congrArg (fun τ ↦ C ∈ @irreducibleComponents _ τ) e).mp hC'

end HopfAlgebra.BorelTorus
