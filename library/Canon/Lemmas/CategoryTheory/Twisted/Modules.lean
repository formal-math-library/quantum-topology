/-
Contravariant dg functors on twisted complexes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Objects

/-!
# Contravariant dg functors on twisted complexes

A contravariant dg functor on a dg category extends to the twisted complexes: an element of the
value at a twisted complex is a family of elements of the values at its summands.

## Main definitions

* `ChainFactorization.ContravariantFunctor.twistedComplexes`: the extension.
* `ChainFactorization.ContravariantFunctor.Hom.twistedComplexes`: the extension of a natural
  transformation.

## Main results

* `ChainFactorization.ContravariantFunctor.Hom.isHomologyIso_twistedComplexes`: the extension of a
  quasi-isomorphism is a quasi-isomorphism.
-/

universe t w v v' u

noncomputable section

namespace ChainFactorization.ContravariantFunctor

open CategoryTheory ChainDGCategory DerivedExtension

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {M N : ContravariantFunctor.{w, u, v, v'} R C}

/-- What is true of homogeneous elements and of sums is true of all elements. -/
theorem obj_induction {a : C} {P : M.obj a → Prop} (x : M.obj a) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (homogeneous : ∀ n, ∀ x ∈ M.deg a n, P x) : P x :=
  letI := M.decomposition a
  DirectSum.Decomposition.inductionOn (M.deg a) zero (fun m => homogeneous _ _ m.2) add x

section Shifted

variable (M) in
/-- The extension to formal shifts. -/
def shifted : ContravariantFunctor.{w, u, v, v'} R (Shifted C) where
  obj X := M.obj X.obj
  deg X n := M.deg X.obj (n + X.shift)
  decomposition X := (isInternal_add (M.decomposition X.obj).isInternal X.shift).chooseDecomposition
  d X := M.d X.obj
  d_mem {X n x} hx := by
    rw [sub_add_eq_add_sub]
    exact M.d_mem hx
  d_d := M.d_d
  act {X Y} := M.act (a := X.obj) (a' := Y.obj)
  act_mem {X Y p q φ x} hφ hx := by
    have h := M.act_mem hφ hx
    rwa [show p + (X.shift - Y.shift) + (q + Y.shift) = p + q + X.shift by ring] at h
  d_act {X Y q} φ x hx := by
    refine (M.d_act φ hx).trans (congrArg (M.act φ (M.d Y.obj x) + ·) ?_)
    refine Eq.trans ?_ (congrArg (fun ψ => q.negOnePow • M.act ψ x)
      (negOnePow_smul_cast (R := R) Y.shift (d X.obj Y.obj φ))).symm
    rw [map_negOnePow_smul, LinearMap.smul_apply, smul_smul, ← Int.negOnePow_add]
  act_id := M.act_id
  act_comp := M.act_comp

/-- The extension of a natural transformation to formal shifts. -/
def Hom.shifted (r : Hom M N) : Hom M.shifted N.shifted where
  app X := r.app X.obj
  app_mem := r.app_mem
  d_app := r.d_app
  app_act := r.app_act

end Shifted

section Sums

open Sums

variable {Z Z' : C} {X Y : Sums.{t} R C}

variable (M Y) in
/-- The action of a row on a family of elements. -/
def rowAct : Row Z Y →ₗ[R] (∀ j, M.obj (Y.obj j)) →ₗ[R] M.obj Z :=
  lift fun j => M.act.compl₂ (LinearMap.proj j)

theorem rowAct_single (j : Y.ι) (a : Z ⟶ Y.obj j) (y : ∀ j, M.obj (Y.obj j)) :
    M.rowAct Y (single Y j a) y = M.act a (y j) :=
  LinearMap.congr_fun (lift_single _ j a) y

theorem rowAct_precomp (a : Z' ⟶ Z) (r : Row Z Y) (y : ∀ j, M.obj (Y.obj j)) :
    M.rowAct Y (precomp Y a r) y = M.act a (M.rowAct Y r y) :=
  lift_ext (F := (M.rowAct Y).flip y ∘ₗ precomp Y a) (G := M.act a ∘ₗ (M.rowAct Y).flip y)
    (fun j b => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, precomp_single, rowAct_single,
        M.act_comp]) r

theorem rowAct_mul (g : Mat X Y) (r : Row Z X) (y : ∀ j, M.obj (Y.obj j)) :
    M.rowAct Y (mul g r) y = M.rowAct X r fun i => M.rowAct Y (g i) y :=
  lift_ext (F := (M.rowAct Y).flip y ∘ₗ mul g)
    (G := (M.rowAct X).flip fun i => M.rowAct Y (g i) y) (fun i a => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, mul_single, rowAct_single,
        rowAct_precomp]) r

theorem rowAct_eq_zero {r : Row Z Y} {y : ∀ j, M.obj (Y.obj j)} (h : ∀ j, r j = 0 ∨ y j = 0) :
    M.rowAct Y r y = 0 :=
  row_induction (P := fun r => M.rowAct Y r y = 0) (S := fun j => LinearMap.ker (M.act.flip (y j)))
    (fun j => LinearMap.mem_ker.2 (by rcases h j with h | h <;> simp [h])) (by simp)
    (fun r r' h h' => by rw [map_add, LinearMap.add_apply, h, h', add_zero]) fun j a ha => by
      rw [rowAct_single]
      exact ha

theorem app_rowAct (r : Hom M N) (f : Row Z Y) (y : ∀ j, M.obj (Y.obj j)) :
    r.app Z (M.rowAct Y f y) = N.rowAct Y f fun j => r.app (Y.obj j) (y j) :=
  lift_ext (F := r.app Z ∘ₗ (M.rowAct Y).flip y)
    (G := (N.rowAct Y).flip fun j => r.app (Y.obj j) (y j)) (fun j a => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, rowAct_single, r.app_act]) f

variable (M X) in
/-- The homogeneous families of elements. -/
def familyDeg (n : ℤ) : Submodule R (∀ i, M.obj (X.obj i)) :=
  Submodule.pi Set.univ fun i => M.deg (X.obj i) n

theorem mem_familyDeg {n : ℤ} {x : ∀ i, M.obj (X.obj i)} :
    x ∈ M.familyDeg X n ↔ ∀ i, x i ∈ M.deg (X.obj i) n := by simp [familyDeg]

theorem iSupIndep_familyDeg : iSupIndep (M.familyDeg X) :=
  iSupIndep_of_components (κ := X.ι) (fun i => LinearMap.proj i) (fun _ hx => funext hx)
    (fun i => (M.decomposition (X.obj i)).isInternal.submodule_iSupIndep)
    fun _ _ hx => mem_familyDeg.1 hx

variable (M X) in
/-- The finite sums of homogeneous families. -/
def boundedFamilies : Submodule R (∀ i, M.obj (X.obj i)) := ⨆ n, M.familyDeg X n

theorem familyDeg_le_bounded (n : ℤ) : M.familyDeg X n ≤ M.boundedFamilies X :=
  le_iSup (M.familyDeg X) n

theorem piMap_mem_bounded {f : ∀ i, M.obj (X.obj i) →ₗ[R] N.obj (X.obj i)} {m : ℤ → ℤ}
    (hf : ∀ i {n x}, x ∈ M.deg (X.obj i) n → f i x ∈ N.deg (X.obj i) (m n))
    {x : ∀ i, M.obj (X.obj i)} (hx : x ∈ M.boundedFamilies X) :
    LinearMap.piMap f x ∈ N.boundedFamilies X := by
  suffices h : M.boundedFamilies X ≤ (N.boundedFamilies X).comap (LinearMap.piMap f) from h hx
  exact iSup_le fun n x hx => familyDeg_le_bounded _
    (mem_familyDeg.2 fun i => hf i (mem_familyDeg.1 hx i))

theorem rowAct_mem {p q : ℤ} {r : Row Z Y} (hr : ∀ j, r j ∈ homDeg Z (Y.obj j) p)
    {y : ∀ j, M.obj (Y.obj j)} (hy : y ∈ M.familyDeg Y q) : M.rowAct Y r y ∈ M.deg Z (p + q) :=
  row_induction (P := fun r => M.rowAct Y r y ∈ M.deg Z (p + q)) hr
    (by rw [map_zero]; exact zero_mem _)
    (fun r r' h h' => by rw [map_add]; exact add_mem h h') fun j a ha => by
      rw [rowAct_single]
      exact M.act_mem ha (mem_familyDeg.1 hy j)

theorem d_rowAct (r : Row Z Y) {q : ℤ} {y : ∀ j, M.obj (Y.obj j)} (hy : y ∈ M.familyDeg Y q) :
    M.d Z (M.rowAct Y r y) = M.rowAct Y r (fun j => M.d (Y.obj j) (y j)) +
      q.negOnePow • M.rowAct Y (rowD Z Y r) y := by
  rw [← negOnePow_smul_cast (R := R)]
  exact lift_ext (F := M.d Z ∘ₗ (M.rowAct Y).flip y)
    (G := (M.rowAct Y).flip (fun j => M.d (Y.obj j) (y j)) +
      ((q.negOnePow : ℤ) : R) • (M.rowAct Y).flip y ∘ₗ rowD Z Y) (fun j a => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply,
          LinearMap.smul_apply, rowAct_single, rowD_single, M.d_act a (mem_familyDeg.1 hy j),
          negOnePow_smul_cast]) r

variable (M X Y) in
/-- The action of a matrix on a family of elements. -/
def matAct : Mat X Y →ₗ[R] (∀ j, M.obj (Y.obj j)) →ₗ[R] ∀ i, M.obj (X.obj i) :=
  LinearMap.mk₂ R (fun f y i => M.rowAct Y (f i) y)
    (fun f g y => funext fun i => by rw [Pi.add_apply, map_add]; rfl)
    (fun c f y => funext fun i => by rw [Pi.smul_apply, map_smul]; rfl)
    (fun f y z => funext fun i => map_add _ y z) fun c f y => funext fun i => map_smul _ c y

theorem matAct_mem {f : Mat X Y} {y : ∀ j, M.obj (Y.obj j)} {p q : ℤ} (hf : f ∈ matDeg X Y p)
    (hy : y ∈ M.familyDeg Y q) : M.matAct X Y f y ∈ M.familyDeg X (p + q) :=
  mem_familyDeg.2 fun i => rowAct_mem (hf i) hy

theorem matAct_mem_bounded {f : Mat X Y} {y : ∀ j, M.obj (Y.obj j)} (hf : f ∈ bounded X Y)
    (hy : y ∈ M.boundedFamilies Y) : M.matAct X Y f y ∈ M.boundedFamilies X := by
  have h := Submodule.apply_mem_map₂ (M.matAct X Y) hf hy
  simp only [bounded, boundedFamilies, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right] at h
  exact (iSup₂_le fun p q => Submodule.map₂_le.2 fun f hf y hy =>
    familyDeg_le_bounded _ (matAct_mem hf hy)) h

variable (M) in
/-- The extension to formal direct sums. -/
def sums : ContravariantFunctor.{w, max (t + 1) u, max t v, max t v'} R (Sums.{t} R C) where
  obj X := ModuleCat.of R (M.boundedFamilies X)
  deg X n := (M.familyDeg X n).comap (M.boundedFamilies X).subtype
  decomposition X := (isInternal_iSup (M := ∀ i, M.obj (X.obj i))
    iSupIndep_familyDeg).chooseDecomposition
  d X := (LinearMap.piMap fun i => M.d (X.obj i)).restrict fun _ => piMap_mem_bounded
    fun _ _ _ => M.d_mem
  d_mem hx := mem_familyDeg.2 fun i => M.d_mem (mem_familyDeg.1 hx i)
  d_d x := Subtype.ext (funext fun i => M.d_d (x.1 i))
  act {X Y} := LinearMap.mk₂ R (fun f y => ⟨M.matAct X Y f.1 y.1, matAct_mem_bounded f.2 y.2⟩)
    (fun f g y => Subtype.ext (LinearMap.map_add₂ _ f.1 g.1 y.1))
    (fun c f y => Subtype.ext (LinearMap.map_smul₂ _ c f.1 y.1))
    (fun _ y z => Subtype.ext (map_add _ y.1 z.1)) fun c _ y => Subtype.ext (map_smul _ c y.1)
  act_mem := matAct_mem
  d_act φ _ hx := Subtype.ext (funext fun i => d_rowAct (φ.1 i) hx)
  act_id x := Subtype.ext (funext fun i => (rowAct_single i _ x.1).trans (M.act_id (x.1 i)))
  act_comp φ ψ x := Subtype.ext (funext fun i => rowAct_mul ψ.1 (φ.1 i) x.1)

/-- The extension of a natural transformation to formal direct sums. -/
def Hom.sums (r : Hom M N) : Hom M.sums.{t} N.sums where
  app X := (LinearMap.piMap fun i => r.app (X.obj i)).restrict fun _ => piMap_mem_bounded
    fun _ _ _ => r.app_mem
  app_mem hx := mem_familyDeg.2 fun i => r.app_mem (mem_familyDeg.1 hx i)
  d_app x := Subtype.ext (funext fun i => r.d_app (x.1 i))
  app_act φ x := Subtype.ext (funext fun i => app_rowAct r (φ.1 i) x.1)

end Sums

section Twisted

variable {X Y : Twisted R C}

variable (M X) in
/-- The differential at a twisted object. -/
def twistedD : M.obj X.obj →ₗ[R] M.obj X.obj :=
  M.d X.obj - M.act X.twist ∘ₗ degreeSign M.toComplexFamily X.obj

theorem twistedD_apply {n : ℤ} {x : M.obj X.obj} (hx : x ∈ M.deg X.obj n) :
    M.twistedD X x = M.d X.obj x - n.negOnePow • M.act X.twist x := by
  rw [twistedD, LinearMap.sub_apply, LinearMap.comp_apply, degreeSign_apply _ hx,
    map_negOnePow_smul]

theorem twistedD_mem {n : ℤ} {x : M.obj X.obj} (hx : x ∈ M.deg X.obj n) :
    M.twistedD X x ∈ M.deg X.obj (n - 1) := by
  rw [twistedD_apply hx, Units.smul_def]
  refine sub_mem (M.d_mem hx) (zsmul_mem ?_ _)
  have h := M.act_mem X.twist_mem hx
  rwa [neg_add_eq_sub] at h

theorem twistedD_twistedD (x : M.obj X.obj) : M.twistedD X (M.twistedD X x) = 0 := by
  induction x using obj_induction with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | homogeneous n x hx =>
    have h := congrArg (fun φ => M.act φ x) X.maurerCartan
    simp only [map_add, LinearMap.add_apply, M.act_comp, map_zero, LinearMap.zero_apply] at h
    rw [twistedD_apply (twistedD_mem hx), twistedD_apply hx, Int.negOnePow_sub, Int.negOnePow_one]
    rcases Int.units_eq_one_or n.negOnePow with h' | h' <;>
      simp [h', M.d_act _ hx, M.d_d, eq_neg_of_add_eq_zero_left h]

theorem twistedD_act {q : ℤ} (φ : X.obj ⟶ Y.obj) {x : M.obj Y.obj} (hx : x ∈ M.deg Y.obj q) :
    M.twistedD X (M.act φ x) = M.act φ (M.twistedD Y x) +
      q.negOnePow • M.act (Twisted.diff X Y φ) x := by
  induction φ using hom_induction with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply, hf, hg, smul_add]
    abel
  | homogeneous n φ hφ =>
    rw [twistedD_apply (M.act_mem hφ hx), twistedD_apply hx, Twisted.diff_apply hφ, M.d_act φ hx,
      Int.negOnePow_add]
    rcases Int.units_eq_one_or n.negOnePow with h | h <;>
      rcases Int.units_eq_one_or q.negOnePow with h' | h' <;> simp [h, h', M.act_comp] <;> abel

theorem app_twistedD (r : Hom M N) (x : M.obj X.obj) :
    r.app X.obj (M.twistedD X x) = N.twistedD X (r.app X.obj x) := by
  induction x using obj_induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous n x hx => rw [twistedD_apply hx, twistedD_apply (r.app_mem hx), map_sub,
      map_negOnePow_smul, r.d_app, r.app_act]

theorem twistedD_of_twist_eq_zero (h : X.twist = 0) : M.twistedD X = M.d X.obj := by
  rw [twistedD, h, map_zero, LinearMap.zero_comp, sub_zero]

variable (M) in
/-- The extension to twisted objects. -/
def twisted : ContravariantFunctor.{w, max u v, v, v'} R (Twisted R C) where
  obj X := M.obj X.obj
  deg X := M.deg X.obj
  decomposition X := M.decomposition X.obj
  d := M.twistedD
  d_mem := twistedD_mem
  d_d := twistedD_twistedD
  act {X Y} := M.act (a := X.obj) (a' := Y.obj)
  act_mem := M.act_mem
  d_act := twistedD_act
  act_id := M.act_id
  act_comp := M.act_comp

/-- The extension of a natural transformation to twisted objects. -/
def Hom.twisted (r : Hom M N) : Hom M.twisted N.twisted where
  app X := r.app X.obj
  app_mem := r.app_mem
  d_app := app_twistedD r
  app_act := r.app_act

end Twisted

section TwistedComplexes

variable (M) in
/-- The extension to twisted complexes. -/
def twistedComplexes :
    ContravariantFunctor.{w, max (t + 1) u v, max t v, max t v'} R (TwistedComplexes.{t} R C) :=
  M.shifted.sums.twisted

/-- The extension of a natural transformation to twisted complexes. -/
def Hom.twistedComplexes (r : Hom M N) : Hom M.twistedComplexes.{t} N.twistedComplexes :=
  r.shifted.sums.twisted

variable {X : TwistedComplexes.{t} R C} {ρ : X.obj.ι → ℕ}

/-- An element of the value at a twisted complex is a family of elements of the values at the
summands. -/
theorem isProduct_twistedComplexes (hX : X.HasRank ρ) :
    (GComplex.ofFamily M.twistedComplexes.toComplexFamily X).IsProduct ρ
      (fun i => GComplex.ofFamily M.shifted.toComplexFamily (X.obj.obj i))
      (fun i => LinearMap.proj i ∘ₗ (M.shifted.boundedFamilies X.obj).subtype) where
  mem hx i := mem_familyDeg.1 hx i
  eq_zero _ h := Subtype.ext (funext h)
  exists_mem {n y} hy := ⟨⟨y, familyDeg_le_bounded n (mem_familyDeg.2 hy)⟩, mem_familyDeg.2 hy,
    fun _ => rfl⟩
  ev_d {n x} i hx h := by
    have h₁ : M.shifted.rowAct X.obj (X.twist.1 i) x.1 = 0 := rowAct_eq_zero fun j =>
      (le_or_gt (ρ i) (ρ j)).imp (hX i j) (h j)
    refine (congrFun (congrArg Subtype.val (twistedD_apply (M := M.shifted.sums) hx)) i).trans ?_
    exact sub_eq_self.2 ((congrArg (n.negOnePow • ·) h₁).trans (smul_zero _))

/-- **The extension of a quasi-isomorphism to twisted complexes is a quasi-isomorphism.** -/
theorem Hom.isHomologyIso_twistedComplexes (r : Hom M N) (hX : X.HasRank ρ)
    (h : ∀ i, IsHomologyIso (M.d (X.obj.obj i).obj) (N.d _) (r.app (X.obj.obj i).obj)) :
    IsHomologyIso (M.twistedComplexes.d X) (N.twistedComplexes.d X) (r.twistedComplexes.app X) :=
  (isProduct_twistedComplexes hX).isHomologyIso (isProduct_twistedComplexes hX)
    r.twistedComplexes.app_mem (LinearMap.ext r.twistedComplexes.d_app)
    (fun _ _ _ hx => r.shifted.app_mem hx) (fun _ _ _ => rfl) h

section Inclusion

variable [DGSymmetricMonoidalCategory R C] {a a' : C}

variable (M a) in
/-- The extension has the same value at an object. -/
def inclusionValue : M.twistedComplexes.obj ((TwistedComplexes.inclusion.{t} R C).obj a) →ₗ[R]
    M.obj a :=
  LinearMap.proj (φ := fun _ : PUnit => M.obj a) PUnit.unit ∘ₗ
    (M.shifted.boundedFamilies (Sums.of ⟨a, 0⟩)).subtype

theorem inclusionValue_bijective : Function.Bijective (M.inclusionValue.{t} a) := by
  refine ⟨fun x y h => Subtype.ext (funext fun _ => h), fun y => ⟨⟨fun _ => y, ?_⟩, rfl⟩⟩
  induction y using obj_induction with
  | zero => exact zero_mem (M.shifted.boundedFamilies (Sums.of ⟨a, 0⟩))
  | add x y hx hy => exact add_mem hx hy
  | homogeneous n y hy =>
    refine familyDeg_le_bounded n (mem_familyDeg.2 fun _ => ?_)
    change y ∈ M.deg a (n + 0)
    rwa [add_zero]

theorem inclusionValue_d (x) :
    M.inclusionValue.{t} a (M.twistedComplexes.d _ x) = M.d a (M.inclusionValue a x) :=
  congrFun (congrArg Subtype.val (LinearMap.congr_fun (twistedD_of_twist_eq_zero
    (M := M.shifted.sums) (X := (TwistedComplexes.inclusion.{t} R C).obj a) rfl) x)) PUnit.unit

theorem app_inclusionValue (r : Hom M N) (x) : r.app a (M.inclusionValue.{t} a x) =
    N.inclusionValue a (r.twistedComplexes.app _ x) := rfl

end Inclusion

end TwistedComplexes

end ChainFactorization.ContravariantFunctor
