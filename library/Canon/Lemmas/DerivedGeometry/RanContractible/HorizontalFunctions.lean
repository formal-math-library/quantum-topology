/-
Horizontal families of functions on a geometrically connected scheme are constants.
-/
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.RanContractible.FiniteTypeSeparation
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Horizontal families of functions are constant

Let `X` be geometrically connected and locally of finite type over a perfect field `k`. A natural
family attaching to each point of `X` in an algebra `A` of finite type an element of `A`, equal at
two points with the same restriction to the reduced quotient, is a constant: its values glue to a
global function, which near every closed point satisfies the minimal polynomial of its value there,
so it generates a finite separable extension through which the structure map of `X` factors, and
geometric connectedness makes this extension trivial.

## Main results

* `DerivedGeometry.HorizontalFamily.exists_eq_algebraMap`: such a family is a constant.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Polynomial TopologicalSpace

namespace DerivedGeometry.HorizontalFamily

variable {k : Type u} [Field k]

/-- If the spectrum of a finite separable extension `L` of `k` stays connected over an algebraic
closure, then `L` is `k`. -/
theorem bijective_algebraMap_of_connectedSpace_tensor (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L] [Algebra.IsSeparable k L]
    [ConnectedSpace (PrimeSpectrum (TensorProduct k L (AlgebraicClosure k)))] :
    Function.Bijective (algebraMap k L) := by
  let K := AlgebraicClosure k
  have : IsArtinianRing (TensorProduct k L K) := by
    have : Module.Finite K (TensorProduct k K L) := inferInstance
    have : IsArtinianRing (TensorProduct k K L) := IsArtinianRing.of_finite K _
    exact (Algebra.TensorProduct.comm k K L).toRingEquiv.isArtinianRing
  have hsub : Subsingleton (PrimeSpectrum (TensorProduct k L K)) :=
    PreconnectedSpace.trivial_of_discrete
  have hσ : ∀ σ τ : L →ₐ[k] K, σ = τ := by
    intro σ τ
    let ψ (σ : L →ₐ[k] K) : TensorProduct k L K →ₐ[k] K :=
      Algebra.TensorProduct.lift σ (AlgHom.id k K) fun _ _ => Commute.all _ _
    have hp : ∀ σ, (RingHom.ker (ψ σ).toRingHom).IsPrime := fun σ => RingHom.ker_isPrime _
    have h := congrArg PrimeSpectrum.asIdeal
      (Subsingleton.elim (⟨_, hp σ⟩ : PrimeSpectrum (TensorProduct k L K)) ⟨_, hp τ⟩)
    ext l
    have hl : l ⊗ₜ[k] (1 : K) - 1 ⊗ₜ[k] σ l ∈ RingHom.ker (ψ σ).toRingHom := by simp [ψ]
    simp only at h
    rw [h] at hl
    simp only [ψ, RingHom.mem_ker] at hl
    have h2 : τ l - σ l = 0 := by simpa using hl
    exact (sub_eq_zero.mp h2).symm
  have : Subsingleton (L →ₐ[k] K) := ⟨hσ⟩
  have hcard : Module.finrank k L = 1 := by
    rw [← AlgHom.card k L K]
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
      (Fintype.card_pos_iff.mpr ⟨IsAlgClosed.lift⟩)
  exact Algebra.bijective_algebraMap_iff.mpr (Subalgebra.bot_eq_top_of_finrank_eq_one hcard).symm

variable [PerfectField k] (X : Over (Spec (.of k)))

omit [PerfectField k] in
/-- A global function on a connected scheme, locally of finite type over `k`, which near every
closed point is killed by a monic irreducible polynomial is killed by one such polynomial. -/
theorem exists_irreducible_aeval_eq_zero [ConnectedSpace X.left] [LocallyOfFiniteType X.hom]
    (φ : k →+* Γ(X.left, ⊤)) (g : Γ(X.left, ⊤))
    (h : ∀ x ∈ closedPoints X.left, ∃ (P : k[X]) (W : X.left.Opens), P.Monic ∧ Irreducible P ∧
      x ∈ W ∧ X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (P.eval₂ φ g) = 0) :
    ∃ P : k[X], P.Monic ∧ Irreducible P ∧ P.eval₂ φ g = 0 := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let Z (P : k[X]) : Set X.left := {x | ∃ W : X.left.Opens, x ∈ W ∧
    X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (P.eval₂ φ g) = 0}
  let I : Set k[X] := {P | P.Monic ∧ Irreducible P}
  have hopen : ∀ P, IsOpen (Z P) := by
    refine fun P => isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨W, hx, hW⟩
    exact ⟨W, fun y hy => ⟨W, hy, hW⟩, W.2, hx⟩
  have hcover : ⋃ P ∈ I, Z P = Set.univ := by
    by_contra hne
    have hclosed : IsClosed (⋃ P ∈ I, Z P)ᶜ := (isOpen_biUnion fun P _ => hopen P).isClosed_compl
    have hd : (⋃ P ∈ I, Z P)ᶜ ∩ closedPoints X.left = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx hxc
      obtain ⟨P, W, h1, h2, h3, h4⟩ := h x hxc
      exact hx ⟨P, ⟨h1, h2⟩, W, h3, h4⟩
    have := JacobsonSpace.closure_inter_closedPoints_eq_closure
      (S := (⋃ P ∈ I, Z P)ᶜ) hclosed.isLocallyClosed
    rw [hd, closure_empty, hclosed.closure_eq, eq_comm, Set.compl_empty_iff] at this
    exact hne this
  have hdisj : ∀ P ∈ I, ∀ Q ∈ I, P ≠ Q → Disjoint (Z P) (Z Q) := by
    rintro P ⟨hPm, hPi⟩ Q ⟨hQm, hQi⟩ hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨W, hxW, hW⟩ ⟨W', hxW', hW'⟩
    have hndvd : ¬ P ∣ Q := fun hd =>
      hne (eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hd))
    obtain ⟨a, b, hab⟩ := hPi.coprime_iff_not_dvd.mpr hndvd
    have : Nonempty (W ⊓ W' : X.left.Opens) := ⟨⟨x, hxW, hxW'⟩⟩
    let r := (X.left.presheaf.map (homOfLE (le_top : W ⊓ W' ≤ ⊤)).op).hom
    have e1 : r (P.eval₂ φ g) = 0 := by
      have := congrArg (X.left.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op) hW
      rwa [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at this
    have e2 : r (Q.eval₂ φ g) = 0 := by
      have := congrArg (X.left.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op) hW'
      rwa [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at this
    have := congrArg (fun R : k[X] => r (R.eval₂ φ g)) hab
    simp only [eval₂_add, eval₂_mul, eval₂_one, map_add, map_mul, map_one, e1, e2, mul_zero,
      add_zero, zero_ne_one] at this
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp (hcover.symm ▸ Set.mem_univ x)
  have huniv : Z P = Set.univ := by
    refine IsClopen.eq_univ ⟨?_, hopen P⟩ ⟨x, hxP⟩
    have : (Z P)ᶜ = ⋃ Q ∈ I \ {P}, Z Q := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun hy => ?_, ?_⟩
      · obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp (hcover.symm ▸ Set.mem_univ y)
        exact ⟨Q, ⟨hQ, fun e => hy (e ▸ hyQ)⟩, hyQ⟩
      · rintro ⟨Q, ⟨hQ, hne⟩, hyQ⟩ hyP
        exact Set.disjoint_left.mp (hdisj Q hQ P hP hne) hyQ hyP
    rw [← isOpen_compl_iff, this]
    exact isOpen_biUnion fun Q _ => hopen Q
  have hall : ∀ y : X.left, ∃ W : X.left.Opens, y ∈ W ∧
      X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (P.eval₂ φ g) = 0 :=
    fun y => (huniv.symm ▸ Set.mem_univ y : y ∈ Z P)
  choose W hyW hW using hall
  refine ⟨P, hP.1, hP.2, ?_⟩
  exact TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf W ⊤ (fun y => homOfLE le_top)
    (fun y _ => Opens.mem_iSup.mpr ⟨y, hyW y⟩) _ 0 fun y => (hW y).trans (map_zero _).symm

omit [PerfectField k] in
/-- The algebra map of the functions on an open of `X`. -/
theorem algebraMap_comp_appLE {V U : X.left.Opens} (e : V ≤ U) (i : U ≤ X.hom ⁻¹ᵁ ⊤) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ U i) ≫ X.left.presheaf.map (homOfLE e).op =
      (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ V (e.trans i) := by
  rw [Category.assoc, Scheme.Hom.appLE_map]

omit [PerfectField k] in
/-- The algebra of functions on an open of `X`. -/
noncomputable def functions (U : X.left.Opens) : CommAlgCat.{u} k :=
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ U le_top).hom.toAlgebra
  CommAlgCat.of k Γ(X.left, U)

omit [PerfectField k] in
/-- The point of `X` of an affine open subscheme. -/
noncomputable def affinePoint {U : X.left.Opens} (hU : IsAffineOpen U) :
    ((Scheme.schemePoints (.of k)).obj X).obj (functions X U) :=
  Over.homMk hU.fromSpec (by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top (Spec (.of k))) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm)

omit [PerfectField k] in
/-- The functions on an affine open of a scheme locally of finite type are an algebra of finite
type. -/
theorem finiteType_functions [LocallyOfFiniteType X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType k (functions X U) :=
  RingHom.finiteType_algebraMap.mp (by
    refine RingHom.FiniteType.comp
      (LocallyOfFiniteType.finiteType_appLE X.hom (isAffineOpen_top _) hU le_top) ?_
    exact RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of k)).inv).surjective)

/-- A natural family of functions on the points of a geometrically connected scheme, locally of
finite type over a perfect field, which only depends on the reduced points is a constant. -/
theorem exists_eq_algebraMap [GeometricallyConnected X.hom] [LocallyOfFiniteType X.hom]
    (f : ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A],
      ((Scheme.schemePoints (.of k)).obj X).obj A → A)
    (hnat : ∀ (A B : CommAlgCat.{u} k) [Algebra.FiniteType k A] [Algebra.FiniteType k B]
      (φ : A ⟶ B) (x : ((Scheme.schemePoints (.of k)).obj X).obj A),
      f B (((Scheme.schemePoints (.of k)).obj X).map φ x) = φ.hom (f A x))
    (hcongr : ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A]
      (x y : ((Scheme.schemePoints (.of k)).obj X).obj A),
      ((Scheme.schemePoints (.of k)).obj X).map
          (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical A))) x =
        ((Scheme.schemePoints (.of k)).obj X).map
          (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical A))) y → f A x = f A y) :
    ∃ c : k, ∀ (A : CommAlgCat.{u} k) [Algebra.FiniteType k A]
      (x : ((Scheme.schemePoints (.of k)).obj X).obj A), f A x = algebraMap k A c := by
  classical
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have hres : ∀ {V U : X.left.Opens} (_ : V ≤ U) (hV : IsAffineOpen V) (hU : IsAffineOpen U)
      (i : functions X U ⟶ functions X V), (∀ a, i.hom a = X.left.presheaf.map (homOfLE ‹V ≤ U›).op a) →
      ((Scheme.schemePoints (.of k)).obj X).map i (affinePoint X hU) = affinePoint X hV := by
    intro V U e hV hU i hi
    refine Over.OverMorphism.ext ?_
    refine Eq.trans ?_ (hU.map_fromSpec hV (homOfLE e).op)
    show Spec.map _ ≫ hU.fromSpec = _
    congr 2
    ext a
    exact hi a
  -- the sections given by the family on the affine opens glue
  let U : X.left.affineOpens → X.left.Opens := Subtype.val
  let sf (i : X.left.affineOpens) : Γ(X.left, U i) :=
    letI := finiteType_functions X i.2
    f (functions X i.1) (affinePoint X i.2)
  have hsf : ∀ (i j : X.left.affineOpens) (e : U j ≤ U i),
      X.left.presheaf.map (homOfLE e).op (sf i) = sf j := by
    intro i j e
    let := finiteType_functions X i.2
    let := finiteType_functions X j.2
    let r : functions X i.1 ⟶ functions X j.1 := CommAlgCat.ofHom (X := functions X i.1)
      (Y := functions X j.1) (AlgHom.mk (X.left.presheaf.map (homOfLE e).op).hom
        fun c => congrArg (fun t => t.hom c) (algebraMap_comp_appLE X e le_top))
    have h := hnat _ _ r (affinePoint X i.2)
    rw [hres e j.2 i.2 r fun a => rfl] at h
    exact h.symm
  have hcompat : TopCat.Presheaf.IsCompatible X.left.presheaf U sf := by
    intro i j
    refine TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf
      (fun l : {l : X.left.affineOpens // U l ≤ U i ⊓ U j} => U l.1) (U i ⊓ U j)
      (fun l => homOfLE l.2) ?_ _ _ fun l => ?_
    · intro x hx
      obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset hx
      exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hle⟩, hxW⟩
    · change X.left.presheaf.map _ (X.left.presheaf.map _ _) =
        X.left.presheaf.map _ (X.left.presheaf.map _ _)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      exact (hsf i l.1 (l.2.trans inf_le_left)).trans (hsf j l.1 (l.2.trans inf_le_right)).symm
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.left.sheaf U ⊤
    (fun _ => homOfLE le_top) (iSup_affineOpens_eq_top X.left).ge sf hcompat
  let φ : k →+* Γ(X.left, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top).hom
  -- near a closed point the function satisfies the minimal polynomial of its value
  obtain ⟨P, hPm, hPi, hP⟩ := exists_irreducible_aeval_eq_zero X φ g (fun x hx => by
    obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    let := finiteType_functions X hW
    let A := functions X W
    let p : PrimeSpectrum A := hW.primeIdealOf ⟨x, hxW⟩
    have : p.asIdeal.IsMaximal := by
      refine PrimeSpectrum.isClosed_singleton_iff_isMaximal p |>.mp ?_
      have hp : hW.fromSpec p = x := hW.fromSpec_primeIdealOf ⟨x, hxW⟩
      have : ({p} : Set (PrimeSpectrum A)) = hW.fromSpec ⁻¹' {x} := by
        ext q
        exact ⟨fun hq => by rw [Set.mem_singleton_iff.mp hq]; exact hp,
          fun hq => hW.fromSpec.isOpenEmbedding.injective (hq.trans hp.symm)⟩
      rw [this]
      exact hx.preimage hW.fromSpec.continuous
    let v := f (CommAlgCat.of k (A ⧸ p.asIdeal))
      (((Scheme.schemePoints (.of k)).obj X).map (residue A p.asIdeal) (affinePoint X hW))
    let : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have : Module.Finite k (A ⧸ p.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
    obtain ⟨s, hs, hsP⟩ := exists_notMem_mul_aeval_eq_zero hnat hcongr A (affinePoint X hW)
      p.asIdeal (minpoly k v) (minpoly.aeval k v)
    let s' : Γ(X.left, W) := s
    refine ⟨minpoly k v, X.left.basicOpen s', minpoly.monic (Algebra.IsIntegral.isIntegral v),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral v), ?_, ?_⟩
    · have hmem : p ∈ hW.fromSpec ⁻¹ᵁ X.left.basicOpen s' := by
        rw [hW.fromSpec_preimage_basicOpen]
        exact hs
      have hp : hW.fromSpec p = x := hW.fromSpec_primeIdealOf ⟨x, hxW⟩
      exact hp ▸ hmem
    · have e : X.left.basicOpen s' ≤ W := X.left.basicOpen_le s'
      have hgW : X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g =
          f A (affinePoint X hW) := hg ⟨W, hW⟩
      have haeval : X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ((minpoly k v).eval₂ φ g) =
          aeval (f A (affinePoint X hW)) (minpoly k v) := by
        rw [aeval_def, ← hgW]
        refine (hom_eval₂ _ _ (X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom _).trans ?_
        congr 1
        refine RingHom.ext fun c => ?_
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          (algebraMap_comp_appLE X (V := W) (U := ⊤) le_top le_top)) c
      have : X.left.presheaf.map (homOfLE e).op s' *
          X.left.presheaf.map (homOfLE (le_top : X.left.basicOpen s' ≤ ⊤)).op
            ((minpoly k v).eval₂ φ g) = 0 := by
        rw [← homOfLE_comp e le_top, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          haeval]
        refine ((map_mul (X.left.presheaf.map (homOfLE e).op).hom s' _).symm.trans ?_)
        exact (congrArg (X.left.presheaf.map (homOfLE e).op).hom hsP).trans (map_zero _)
      exact ((X.left.toRingedSpace.isUnit_res_basicOpen s').mul_right_eq_zero).mp this)
  -- the function generates a finite separable extension
  have : Fact (Irreducible P) := ⟨hPi⟩
  let L := AdjoinRoot P
  have : Module.Finite k L := hPm.finite_adjoinRoot
  have : Algebra.IsSeparable k L := inferInstance
  let ι : L →+* Γ(X.left, ⊤) := AdjoinRoot.lift φ g hP
  let π : X.left ⟶ Spec (.of L) := X.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ι)
  have hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) = X.hom := by
    rw [Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom ι = CommRingCat.ofHom φ := by
      ext c
      exact AdjoinRoot.lift_of hP
    rw [this]
    have hφ : CommRingCat.ofHom φ = (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop := by
      simp [φ, Scheme.Hom.appLE, Scheme.Hom.appTop]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    rw [hφ, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let K := AlgebraicClosure k
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let a : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have hXK : ConnectedSpace ↥(Limits.pullback X.hom b) :=
    GeometricallyConnected.geometrically_connectedSpace b _ _ (.of_hasPullback X.hom b)
  have : Surjective π := by
    refine ⟨fun y => ⟨(inferInstance : Nonempty X.left).some, ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum L) _ _
  have hmid : ConnectedSpace ↥(Limits.pullback π (Limits.pullback.fst a b)) := by
    have e : Limits.pullback (π ≫ a) b ≅ Limits.pullback X.hom b := Limits.pullback.congrHom hπ rfl
    exact (Limits.pullbackRightPullbackFstIso a b π ≪≫ e).hom.homeomorph.connectedSpace_iff.mpr hXK
  have hLK : ConnectedSpace ↥(Limits.pullback a b) :=
    (Limits.pullback.snd π (Limits.pullback.fst a b)).surjective.connectedSpace
      (Limits.pullback.snd π (Limits.pullback.fst a b)).continuous
  have : ConnectedSpace (PrimeSpectrum (TensorProduct k L K)) :=
    (pullbackSpecIso k L K).hom.homeomorph.connectedSpace_iff.mp hLK
  obtain ⟨c, hc⟩ := (bijective_algebraMap_of_connectedSpace_tensor (k := k) L).2 (AdjoinRoot.root P)
  have hgc : g = φ c :=
    (AdjoinRoot.lift_root hP).symm.trans ((congrArg ι hc.symm).trans (AdjoinRoot.lift_of hP))
  refine ⟨c, eq_algebraMap_of_forall_field hnat hcongr fun R _ hR x => ?_⟩
  -- a point in a field lies in an affine open
  let := hR.toField
  let x₀ : X.left := x.left (default : PrimeSpectrum R)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x₀) (U := ⊤) trivial
  let := finiteType_functions X hW
  have hrange : Set.range x.left ⊆ Set.range hW.fromSpec := by
    rintro _ ⟨q, rfl⟩
    obtain rfl : q = (default : PrimeSpectrum R) := Subsingleton.elim (α := PrimeSpectrum R) q _
    rw [hW.range_fromSpec]
    exact hxW
  obtain ⟨θ₀, hθ⟩ := Spec.map_surjective (IsOpenImmersion.lift hW.fromSpec x.left hrange)
  let θ : CommRingCat.of (functions X W) ⟶ CommRingCat.of R := θ₀
  have hθx : Spec.map θ₀ ≫ hW.fromSpec = x.left := by
    rw [hθ]
    exact IsOpenImmersion.lift_fac _ _ _
  have hθk : CommRingCat.ofHom (algebraMap k (functions X W)) ≫ θ =
      CommRingCat.ofHom (algebraMap k R) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ?_
    have h1 : hW.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (functions X W))) :=
      (affinePoint X hW).w
    have h2 : x.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := x.w
    refine (congrArg (Spec.map θ₀ ≫ ·) h1.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ X.hom) hθx).trans h2
  let t : functions X W ⟶ R := CommAlgCat.ofHom (X := functions X W) (Y := R)
    (AlgHom.mk θ.hom fun c => congrArg (fun h => h.hom c) hθk)
  have hx : ((Scheme.schemePoints (.of k)).obj X).map t (affinePoint X hW) = x := by
    refine Over.OverMorphism.ext ?_
    exact hθx
  rw [← hx, hnat]
  have hgW : X.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g =
      f (functions X W) (affinePoint X hW) := hg ⟨W, hW⟩
  rw [← hgW, hgc]
  refine Eq.trans (congrArg t.hom ?_) (AlgHom.commutes t.hom c)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (algebraMap_comp_appLE X (V := W) (U := ⊤) le_top le_top)) c

end DerivedGeometry.HorizontalFamily
