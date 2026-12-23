import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Dg modules over an algebra in degree zero as cochain complexes

The pieces of a dg module over an algebra `A` in degree zero form a cochain complex of
`A`-modules, the degree `n` sitting in cochain degree `-n`.  The complex of a semifree module is
K-projective, as maps out of a semifree module into a module without homology are null homotopic.

## Main definitions and results

* `DerivedGeometry.DGModule.degreeCochain M`, `DerivedGeometry.DGModule.degreeCochainMap f`;
* `DerivedGeometry.DGModule.quasiIso_degreeCochainMap_iff`;
* `DerivedGeometry.SemifreeModule.isKProjective_degreeCochain`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

namespace DGModule

/-- A map of dg modules is a cycle of degree zero in the complex of maps. -/
theorem toAddMonoidHom_mem_homCycles {B : DGAlgCat.{u} k} {P Q : DGModule B} (f : P ⟶ Q) :
    f.toLinearMap.toAddMonoidHom ∈ homCycles P Q 0 := by
  refine ⟨⟨fun hx => by rw [add_zero]; exact f.map_mem hx, fun _ x => by
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact f.toLinearMap.map_smul _ x⟩, AddMonoidHom.ext fun x => ?_⟩
  rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
  show Q.d (f.toLinearMap x) - f.toLinearMap (P.d x) = 0
  rw [f.map_d, sub_self]

variable (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj)

/-- The module structure over `A` of a dg module over `A` in degree zero. -/
@[implicit_reducible]
def degreeZeroModule : Module A M.carrier :=
  M.module

attribute [local instance] degreeZeroModule

/-- A graded piece, as a submodule. -/
def degreePiece (n : ℤ) : Submodule A M.carrier where
  __ := M.deg n
  smul_mem' a x hx := by
    have h : a • x ∈ M.deg (0 + n) :=
      M.smul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) a) hx
    rwa [zero_add] at h

theorem d_smul_degreeZero (a : A) (x : M.carrier) : M.d (a • x) = a • M.d x := by
  refine (M.d_smul x (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) a)).trans ?_
  rw [show (CommDGAlgCat.ofAlgebra k A).obj.d a = 0 from rfl, Int.negOnePow_zero, Units.val_one,
    one_smul]
  exact (congrArg (· + _) (zero_smul A (x : M.carrier))).trans (zero_add _)

/-- The differential between graded pieces. -/
def pieceD (m : ℤ) : degreePiece M (-m) →ₗ[A] degreePiece M (-(m + 1)) where
  toFun x := ⟨M.d x.1, by
    show M.d x.1 ∈ M.deg (-(m + 1))
    rw [show -(m + 1) = -m - 1 by ring]
    exact M.d_mem x.2⟩
  map_add' x y := Subtype.ext (map_add M.d x.1 y.1)
  map_smul' a x := Subtype.ext (d_smul_degreeZero M a x.1)

/-- The cochain complex of the pieces. -/
noncomputable def degreeCochain : CochainComplex (ModuleCat.{u} A) ℤ :=
  CochainComplex.of (fun m => ModuleCat.of A (degreePiece M (-m)))
    (fun m => ModuleCat.ofHom (pieceD M m))
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (M.d_d x.1))

/-- An element of the complex in the module. -/
noncomputable def cochainVal {m : ℤ} (x : (degreeCochain M).X m) : M.carrier :=
  (show degreePiece M (-m) from x).1

theorem cochainVal_mem {m : ℤ} (x : (degreeCochain M).X m) : cochainVal M x ∈ M.deg (-m) :=
  (show degreePiece M (-m) from x).2

theorem cochainVal_injective (m : ℤ) : Function.Injective (cochainVal M (m := m)) :=
  fun _ _ h => Subtype.ext h

/-- An element of degree `-m`, in the complex. -/
noncomputable def cochainMk (m : ℤ) (x : M.carrier) (hx : x ∈ M.deg (-m)) : (degreeCochain M).X m :=
  show degreePiece M (-m) from ⟨x, hx⟩

@[simp] theorem cochainVal_cochainMk (m : ℤ) (x : M.carrier) (hx : x ∈ M.deg (-m)) :
    cochainVal M (cochainMk M m x hx) = x :=
  rfl

theorem cochainVal_d (m m' : ℤ) (h : m + 1 = m') (x : (degreeCochain M).X m) :
    cochainVal M (((degreeCochain M).d m m').hom x) = M.d (cochainVal M x) := by
  subst h
  rw [show (degreeCochain M).d m (m + 1) = ModuleCat.ofHom (pieceD M m) from
    CochainComplex.of_d (fun m => ModuleCat.of A (degreePiece M (-m)))
      (fun m => ModuleCat.ofHom (pieceD M m)) m]
  rfl

variable {M} {N : DGModule (CommDGAlgCat.ofAlgebra k A).obj} (f : M ⟶ N)

/-- The map of complexes of a map of dg modules. -/
noncomputable def degreeCochainMap : degreeCochain M ⟶ degreeCochain N where
  f m := ModuleCat.ofHom
    { toFun := fun x => cochainMk N m (f.toLinearMap (cochainVal M x))
        (f.map_mem (cochainVal_mem M x))
      map_add' := fun x y => Subtype.ext (map_add f.toLinearMap _ _)
      map_smul' := fun a x => Subtype.ext (f.toLinearMap.map_smul a (cochainVal M x)) }
  comm' := by
    rintro m m' (h : m + 1 = m')
    ext x
    refine cochainVal_injective N m' ?_
    show cochainVal N (((degreeCochain N).d m m').hom _) =
      f.toLinearMap (cochainVal M (((degreeCochain M).d m m').hom x))
    rw [cochainVal_d N m m' h, cochainVal_d M m m' h, f.map_d]
    rfl

theorem cochainVal_degreeCochainMap {m : ℤ} (x : (degreeCochain M).X m) :
    cochainVal N ((degreeCochainMap f).f m x) = f.toLinearMap (cochainVal M x) :=
  rfl

/-- A map of dg modules is a quasi-isomorphism exactly when that of complexes is one. -/
theorem quasiIso_degreeCochainMap_iff :
    QuasiIso (degreeCochainMap f) ↔
      quasiIsomorphisms (CommDGAlgCat.ofAlgebra k A).obj f := by
  have key : ∀ m : ℤ, QuasiIsoAt (degreeCochainMap f) m ↔
      ((∀ z, ((degreeCochain N).d m (m + 1)).hom z = 0 →
          ∃ x w, ((degreeCochain M).d m (m + 1)).hom x = 0 ∧
            z = (degreeCochainMap f).f m x + ((degreeCochain N).d (m - 1) m).hom w) ∧
        ∀ x w, ((degreeCochain M).d m (m + 1)).hom x = 0 →
          (degreeCochainMap f).f m x = ((degreeCochain N).d (m - 1) m).hom w →
            ∃ y, ((degreeCochain M).d (m - 1) m).hom y = x) := fun m => by
    rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (m - 1) m (m + 1) (by simp) (by simp)]
    exact and_congr Iff.rfl
      ⟨fun hi x w hx e => (hi x w hx e).imp fun _ h => h.symm,
        fun hi x w hx e => (hi x w hx e).imp fun _ h => h.symm⟩
  rw [quasiIso_iff]
  constructor
  · intro h n
    obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
    obtain ⟨hs, hi⟩ := (key m).1 (h m)
    have e1 : m - 1 + 1 = m := by ring
    refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨x, w, hx, e⟩ := hs (cochainMk N m y hy.1)
        (cochainVal_injective N _ ((cochainVal_d N m _ rfl _).trans hy.2))
      refine ⟨cochainVal M x, ⟨cochainVal_mem M x,
        (cochainVal_d M m _ rfl x).symm.trans (congrArg (cochainVal M) hx)⟩,
        -cochainVal N w, ?_, ?_⟩
      · rw [show -m + 1 = -(m - 1) by ring]
        exact neg_mem (cochainVal_mem N w)
      · have e' : y = f.toLinearMap (cochainVal M x) + N.d (cochainVal N w) :=
          (congrArg (cochainVal N) e).trans (congrArg (_ + ·) (cochainVal_d N (m - 1) m e1 w))
        rw [map_neg, e']
        abel
    · obtain ⟨w, hw, e⟩ := hb
      rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring] at hw
      obtain ⟨y, ey⟩ := hi (cochainMk M m x hx.1) (cochainMk N (m - 1) w hw)
        (cochainVal_injective M _ ((cochainVal_d M m _ rfl _).trans hx.2))
        (cochainVal_injective N _ (e.symm.trans
          (cochainVal_d N (m - 1) m e1 (cochainMk N (m - 1) w hw)).symm))
      refine ⟨cochainVal M y, ?_, (cochainVal_d M (m - 1) m e1 y).symm.trans
        (congrArg (cochainVal M) ey)⟩
      rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring]
      exact cochainVal_mem M y
  · intro h m
    have e1 : m - 1 + 1 = m := by ring
    refine (key m).2 ⟨fun z hz => ?_, fun x w hx e => ?_⟩
    · obtain ⟨x, hx, w, hw, ew⟩ := (h (-m)).1 (cochainVal N z) ⟨cochainVal_mem N z,
        (cochainVal_d N m _ rfl z).symm.trans (congrArg (cochainVal N) hz)⟩
      rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring] at hw
      refine ⟨cochainMk M m x hx.1, cochainMk N (m - 1) (-w) (neg_mem hw),
        cochainVal_injective M _ ((cochainVal_d M m _ rfl _).trans hx.2),
        cochainVal_injective N _ ?_⟩
      show cochainVal N z = f.toLinearMap x +
        cochainVal N (((degreeCochain N).d (m - 1) m).hom (cochainMk N (m - 1) (-w) (neg_mem hw)))
      rw [cochainVal_d N (m - 1) m e1, cochainVal_cochainMk, map_neg, ew]
      abel
    · obtain ⟨y, hy, ey⟩ := (h (-m)).2 (cochainVal M x) ⟨cochainVal_mem M x,
        (cochainVal_d M m _ rfl x).symm.trans (congrArg (cochainVal M) hx)⟩
        ⟨cochainVal N w, by
          rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring]
          exact cochainVal_mem N w,
          ((congrArg (cochainVal N) e).trans (cochainVal_d N (m - 1) m e1 w)).symm⟩
      rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring] at hy
      exact ⟨cochainMk M (m - 1) y hy,
        cochainVal_injective M _ ((cochainVal_d M (m - 1) m e1 _).trans ey)⟩

section OfComplex

variable (L : CochainComplex (ModuleCat.{u} A) ℤ)

/-- The term in cochain degree `m`, in the dg module of the complex, at degree `n = -m`. -/
noncomputable def inclAt (n m : ℤ) (h : -n = m) : L.X m →ₗ[A] ⨁ j : ℤ, L.X (-j) :=
  (DirectSum.lof A ℤ (fun j => L.X (-j)) n).comp (L.XIsoOfEq h.symm).hom.hom

theorem inclAt_mem (n m : ℤ) (h : -n = m) (y : L.X m) :
    inclAt L n m h y ∈ (DirectSum.of (fun j : ℤ => L.X (-j)) n).range :=
  ⟨(L.XIsoOfEq h.symm).hom y, by
    rw [← DirectSum.lof_eq_of A]
    rfl⟩

theorem inclAt_injective (n m : ℤ) (h : -n = m) : Function.Injective (inclAt L n m h) := by
  subst h
  intro x y e
  exact DirectSum.of_injective (β := fun j => L.X (-j)) n e

theorem exists_inclAt_eq (n m : ℤ) (h : -n = m) {x : ⨁ j : ℤ, L.X (-j)}
    (hx : x ∈ (DirectSum.of (fun j : ℤ => L.X (-j)) n).range) :
    ∃ y, inclAt L n m h y = x := by
  subst h
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, rfl⟩

theorem sumDifferential_inclAt (n m : ℤ) (h : -n = m) (m' : ℤ) (h' : -(n - 1) = m') (y : L.X m) :
    sumDifferential L (inclAt L n m h y) = inclAt L (n - 1) m' h' ((L.d m m').hom y) := by
  subst h
  subst h'
  exact sumDifferential_of L n y

/-- A complex in the complex of pieces of its dg module. -/
noncomputable def toCochainOfComplex : L ⟶ degreeCochain (ofComplex k L) where
  f m := ModuleCat.ofHom
    { toFun := fun y => cochainMk (ofComplex k L) m (inclAt L (-m) m (neg_neg m) y)
        (inclAt_mem L _ _ _ y)
      map_add' := fun x y => Subtype.ext (map_add (inclAt L (-m) m (neg_neg m)) x y)
      map_smul' := fun a x => Subtype.ext ((inclAt L (-m) m (neg_neg m)).map_smul a x) }
  comm' := by
    rintro m m' (h : m + 1 = m')
    subst h
    ext y
    refine cochainVal_injective _ _ ((cochainVal_d _ m _ rfl _).trans ?_)
    show sumDifferential L (inclAt L (-m) m (neg_neg m) y) =
      inclAt L (-(m + 1)) (m + 1) (neg_neg _) ((L.d m (m + 1)).hom y)
    have e : ∀ n (hn : -m - 1 = n) (hm : -n = m + 1),
        sumDifferential L (inclAt L (-m) m (neg_neg m) y) =
          inclAt L n (m + 1) hm ((L.d m (m + 1)).hom y) := by
      rintro n rfl hm
      exact sumDifferential_inclAt L _ _ _ _ hm y
    exact e _ (by ring) _

theorem bijective_toCochainOfComplex (m : ℤ) :
    Function.Bijective ((toCochainOfComplex (k := k) L).f m) := by
  refine ⟨fun x y e => inclAt_injective L _ _ _ (congrArg (cochainVal _) e), fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_inclAt_eq L (-m) m (neg_neg m) (cochainVal_mem _ x)
  exact ⟨y, cochainVal_injective _ _ hy⟩

/-- A complex is the complex of pieces of its dg module. -/
noncomputable def cochainOfComplexIso : L ≅ degreeCochain (ofComplex k L) :=
  haveI : ∀ m, IsIso ((toCochainOfComplex (k := k) L).f m) := fun m =>
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toCochainOfComplex L m)
  HomologicalComplex.Hom.isoOfComponents (fun m => asIso ((toCochainOfComplex (k := k) L).f m))
    fun i j _ => (toCochainOfComplex (k := k) L).comm i j

/-- The dg module of an acyclic complex has no homology. -/
theorem homologyVanishes_ofComplex (hL : L.Acyclic) (n : ℤ) :
    (ofComplex k L).HomologyVanishes n := by
  intro x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
  have hex : (degreeCochain (ofComplex k L)).ExactAt m :=
    (hL m).of_iso (cochainOfComplexIso L)
  rw [HomologicalComplex.exactAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex (cochainMk _ m x hx.1)
    (cochainVal_injective _ _ ((cochainVal_d _ m _ rfl _).trans hx.2))
  refine ⟨cochainVal (m := m - 1) _ y, ?_,
    (cochainVal_d _ (m - 1) m (by ring) y).symm.trans (congrArg (cochainVal _) hy)⟩
  rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring]
  exact cochainVal_mem _ y

variable {L}

/-- The values on a graded piece of the map to the dg module of a complex given by a map of
complexes. -/
noncomputable def pieceValue (φ : degreeCochain M ⟶ L) (n : ℤ) :
    M.deg n →+ ⨁ j : ℤ, L.X (-j) where
  toFun x := inclAt L n (-n) rfl
    (φ.f (-n) (cochainMk M (-n) x.1 (by rw [neg_neg]; exact x.2)))
  map_zero' :=
    (congrArg (inclAt L n (-n) rfl) (map_zero (φ.f (-n)).hom)).trans (map_zero _)
  map_add' x y := by
    rw [← map_add, ← map_add]
    rfl

/-- The map to the dg module of a complex given by a map of complexes, as an additive map. -/
noncomputable def toOfComplexAddHom (φ : degreeCochain M ⟶ L) :
    M.carrier →+ ⨁ j : ℤ, L.X (-j) :=
  letI := M.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid (pieceValue φ)).comp (decomposeAddEquiv M.deg).toAddMonoidHom

theorem toOfComplexAddHom_apply (φ : degreeCochain M ⟶ L) {n m : ℤ} (h : -n = m) {x : M.carrier}
    (hx : x ∈ M.deg (-m)) :
    toOfComplexAddHom φ x = inclAt L n m h (φ.f m (cochainMk M m x hx)) := by
  subst h
  let _ := M.isInternal.chooseDecomposition
  have hx' : x ∈ M.deg n := by rwa [neg_neg] at hx
  show DirectSum.toAddMonoid (pieceValue φ) (decompose M.deg x) = _
  rw [decompose_of_mem M.deg hx', DirectSum.toAddMonoid_of]
  rfl

/-- The map of dg modules to that of a complex given by a map of complexes. -/
noncomputable def toOfComplex (φ : degreeCochain M ⟶ L) : M ⟶ ofComplex k L :=
  have hA : ∀ (a : A) (x : M.carrier),
      toOfComplexAddHom φ (a • x) = (a • (show ⨁ j : ℤ, L.X (-j) from toOfComplexAddHom φ x)) :=
    fun a x => by
      refine M.induction_on (C := fun x => toOfComplexAddHom φ (a • x) =
        a • (show ⨁ j : ℤ, L.X (-j) from toOfComplexAddHom φ x)) x ?_ (fun n y hy => ?_)
        (fun y z ey ez => ?_)
      · rw [smul_zero, map_zero]
        exact (smul_zero a).symm
      · have hy' : y ∈ M.deg (- -n) := by rwa [neg_neg]
        rw [toOfComplexAddHom_apply φ (n := n) rfl hy',
          toOfComplexAddHom_apply φ (n := n) rfl ((degreePiece M _).smul_mem a hy'),
          show cochainMk M (-n) (a • y) _ = a • cochainMk M (-n) y hy' from rfl, map_smul,
          map_smul]
      · rw [smul_add, map_add, map_add, ey, ez]
        exact (smul_add a _ _).symm
  { toLinearMap :=
      { toFun := toOfComplexAddHom φ
        map_add' := map_add _
        map_smul' := hA }
    map_mem := fun {n x} hx => by
      have hx' : x ∈ M.deg (- -n) := by rwa [neg_neg]
      show toOfComplexAddHom φ x ∈ _
      rw [toOfComplexAddHom_apply φ (n := n) rfl hx']
      exact inclAt_mem L _ _ _ _
    map_d := fun x => by
      show toOfComplexAddHom φ (M.d x) = sumDifferential L (toOfComplexAddHom φ x)
      refine M.induction_on (C := fun x => toOfComplexAddHom φ (M.d x) =
        sumDifferential L (toOfComplexAddHom φ x)) x (by simp) (fun n y hy => ?_) fun y z ey ez => by
        simp only [map_add, ey, ez]
      have hy' : y ∈ M.deg (- -n) := by rwa [neg_neg]
      have hd : M.d y ∈ M.deg (- -(n - 1)) := by rw [neg_neg]; exact M.d_mem hy
      rw [toOfComplexAddHom_apply φ (n := n - 1) rfl hd,
        toOfComplexAddHom_apply φ (n := n) rfl hy', sumDifferential_inclAt L n _ rfl _ rfl]
      refine congrArg (inclAt L (n - 1) _ rfl) ?_
      refine Eq.trans ?_ (congrArg (fun g => g (cochainMk M (-n) y hy')) (φ.comm _ _)).symm
      exact congrArg (φ.f _) (cochainVal_injective M _
        (cochainVal_d M (-n) _ (by ring) (cochainMk M (-n) y hy')).symm) }

/-- The map of complexes of `toOfComplex φ` is `φ` followed by the isomorphism. -/
theorem degreeCochainMap_toOfComplex (φ : degreeCochain M ⟶ L) :
    degreeCochainMap (toOfComplex φ) = φ ≫ (cochainOfComplexIso L).hom := by
  ext m x
  refine cochainVal_injective _ _ ((cochainVal_degreeCochainMap _ x).trans ?_)
  exact toOfComplexAddHom_apply φ (neg_neg m) (cochainVal_mem M x)

end OfComplex

/-- A map of dg modules that is the differential of a map of degree one gives a null homotopic
map of complexes. -/
noncomputable def degreeCochainHomotopy (f : M ⟶ N) (h : M.carrier →+ N.carrier)
    (hh : h ∈ gradedHom M N 1) (hf : ∀ x, homD M N 1 h x = f.toLinearMap x) :
    Homotopy (degreeCochainMap f) 0 :=
  have hmem : ∀ {m m' : ℤ} (_ : m' + 1 = m) (x : (degreeCochain M).X m),
      h (cochainVal M x) ∈ N.deg (-m') := fun {m m'} e x => by
    rw [show -m' = -m + 1 by omega]
    exact hh.1 (cochainVal_mem M x)
  have hsmul : ∀ (a : A) (x : M.carrier), h (a • x) = a • h x := fun a x => by
    refine (hh.2 (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) a) x).trans ?_
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  let H : ∀ m m' : ℤ, m' + 1 = m → ((degreeCochain M).X m ⟶ (degreeCochain N).X m') :=
    fun _ m' e => ModuleCat.ofHom
      { toFun := fun x => cochainMk N m' (h (cochainVal M x)) (hmem e x)
        map_add' := fun x y => Subtype.ext (map_add h _ _)
        map_smul' := fun a x => Subtype.ext (hsmul a _) }
  { hom := fun i j => if e : j + 1 = i then H i j e else 0
    zero := fun i j e => dif_neg e
    comm := fun i => by
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
        dif_pos rfl, dif_pos (sub_add_cancel i 1), HomologicalComplex.zero_f, add_zero]
      ext x
      refine cochainVal_injective N _ ?_
      refine ((cochainVal_degreeCochainMap f x).trans (hf _).symm).trans ?_
      rw [homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
        sub_neg_eq_add]
      show N.d (h (cochainVal M x)) + h (M.d (cochainVal M x)) =
        h (cochainVal M (((degreeCochain M).d i (i + 1)).hom x)) +
          cochainVal N (((degreeCochain N).d (i - 1) i).hom (H i (i - 1) (sub_add_cancel i 1) x))
      rw [cochainVal_d M i _ rfl, cochainVal_d N (i - 1) i (sub_add_cancel i 1), add_comm]
      rfl }

end DGModule

namespace SemifreeModule

/-- The complex of a semifree module over an algebra in degree zero is K-projective. -/
theorem isKProjective_degreeCochain (P : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) :
    (DGModule.degreeCochain P.toDGModule).IsKProjective := by
  refine ⟨fun {L} φ hL => ⟨?_⟩⟩
  let f : P.toDGModule ⟶ DGModule.ofComplex k L := DGModule.toOfComplex φ
  have hf : f.toLinearMap.toAddMonoidHom ∈
      DGModule.homCycles P.toDGModule (DGModule.ofComplex k L) 0 :=
    DGModule.toAddMonoidHom_mem_homCycles f
  have hex : ∃ h ∈ DGModule.gradedHom P.toDGModule (DGModule.ofComplex k L) 1,
      ∀ x, DGModule.homD P.toDGModule (DGModule.ofComplex k L) 1 h x = f.toLinearMap x := by
    obtain ⟨h, hh, hhT⟩ := exists_homD_eqOn hf Set.univ (fun _ _ _ _ => trivial) (fun _ _ => True)
      fun i _ h _ _ hw => by
        obtain ⟨w, hw', hdw⟩ := DGModule.homologyVanishes_ofComplex L hL _ hw
        exact ⟨w, by simpa [add_assoc] using hw', trivial, hdw⟩
    rw [zero_add] at hh hhT
    have hm : DGModule.homD P.toDGModule (DGModule.ofComplex k L) 1 h ∈
        DGModule.gradedHom P.toDGModule (DGModule.ofComplex k L) 0 := by
      simpa using DGModule.homD_mem _ _ hh
    exact ⟨h, hh, fun x => apply_eq_of_support hm hf.1 x fun i _ => (hhT i trivial).2⟩
  have hφ : φ = DGModule.degreeCochainMap f ≫ (DGModule.cochainOfComplexIso L).inv := by
    rw [DGModule.degreeCochainMap_toOfComplex, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Homotopy.ofEq hφ).trans (((DGModule.degreeCochainHomotopy f hex.choose
    hex.choose_spec.1 hex.choose_spec.2).compRight _).trans (Homotopy.ofEq Limits.zero_comp))

end SemifreeModule

end DerivedGeometry
