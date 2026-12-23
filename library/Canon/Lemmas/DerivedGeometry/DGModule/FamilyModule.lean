import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Dg modules of families of elements

Modules over varying algebras, all under one algebra `R`, have products of elements.  Groups of
families, one group for each degree, that are stable under the action of `R` and under the
differentials span a dg module over `R`, which maps to each of the modules semilinearly.

## Main definitions

* `DerivedGeometry.DGModule.Family ψ N`: the groups of families;
* `DerivedGeometry.DGModule.Family.toDGModule`: the dg module they span;
* `DerivedGeometry.DGModule.Family.eval`: its map to one of the modules.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {R : DGAlgCat.{u} k} {I : Type u} {A : I → DGAlgCat.{u} k}
  (ψ : ∀ i, R ⟶ A i) (N : ∀ i, DGModule (A i))

/-- The families of elements of modules over algebras under `R`. -/
abbrev FamilyCarrier : Type u :=
  ∀ i, (restrictScalars (ψ i) (N i)).carrier

/-- Groups of families of homogeneous elements, stable under the scalars and the
differentials. -/
structure Family where
  /-- The families of one degree. -/
  elements : ℤ → AddSubgroup (FamilyCarrier ψ N)
  /-- Their members have that degree. -/
  mem : ∀ {e : ℤ} {x : FamilyCarrier ψ N}, x ∈ elements e → ∀ i, x i ∈ (N i).deg e
  /-- Scalars act. -/
  smul_mem : ∀ {m e : ℤ} {a : R.carrier} {x : FamilyCarrier ψ N}, a ∈ R.deg m → x ∈ elements e →
    a • x ∈ elements (m + e)
  /-- The differentials act. -/
  d_mem : ∀ {e : ℤ} {x : FamilyCarrier ψ N}, x ∈ elements e →
    (fun i => (restrictScalars (ψ i) (N i)).d (x i)) ∈ elements (e - 1)

namespace Family

variable {ψ N} (F : Family ψ N)

/-- The sums of homogeneous families. -/
def span : Submodule R.carrier (FamilyCarrier ψ N) where
  toAddSubmonoid := (⨆ e, F.elements e).toAddSubmonoid
  smul_mem' a x (hx : x ∈ ⨆ e, F.elements e) := by
    show a • x ∈ ⨆ e, F.elements e
    classical
    induction a using DirectSum.Decomposition.inductionOn R.deg with
    | zero => rw [zero_smul]; exact zero_mem _
    | add a b ha hb => rw [add_smul]; exact add_mem ha hb
    | @homogeneous m a =>
      induction hx using AddSubgroup.iSup_induction' with
      | hp e y hy => exact AddSubgroup.mem_iSup_of_mem (m + e) (F.smul_mem a.2 hy)
      | h1 => rw [smul_zero]; exact zero_mem _
      | hadd y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz

/-- The differential of families. -/
def spanD : F.span →+ F.span :=
  AddMonoidHom.mk'
    (fun x => ⟨fun i => (restrictScalars (ψ i) (N i)).d (x.1 i), by
      obtain ⟨x, hx⟩ := x
      change x ∈ ⨆ e, F.elements e at hx
      show (fun i => (restrictScalars (ψ i) (N i)).d (x i)) ∈ ⨆ e, F.elements e
      induction hx using AddSubgroup.iSup_induction' with
      | hp e y hy => exact AddSubgroup.mem_iSup_of_mem (e - 1) (F.d_mem hy)
      | h1 => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
      | hadd y z _ _ hy hz => simp only [Pi.add_apply, map_add]; exact add_mem hy hz⟩)
    fun x y => Subtype.ext (funext fun i => map_add _ (x.1 i) (y.1 i))

/-- The dg module spanned by the families. -/
noncomputable def toDGModule : DGModule R where
  carrier := F.span
  deg e := (F.elements e).comap F.span.subtype.toAddMonoidHom
  isInternal := by
    classical
    let S (e : ℤ) : AddSubgroup F.span := (F.elements e).comap F.span.subtype.toAddMonoidHom
    let ev (i : I) (e : ℤ) : S e →+ (N i).deg e :=
      AddMonoidHom.mk' (fun x => ⟨x.1.1 i, F.mem x.2 i⟩) fun _ _ => rfl
    have key : ∀ i z, DirectSum.coeAddMonoidHom (N i).deg (DirectSum.map (ev i) z) =
        (DirectSum.coeAddMonoidHom S z).1 i := fun i z => by
      induction z using DirectSum.induction_on with
      | zero => simp only [map_zero]; rfl
      | of e x =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add z w hz hw => simp only [map_add, hz, hw]; rfl
    refine ⟨fun z w hzw => DFinsupp.ext fun e => Subtype.ext (Subtype.ext (funext fun i => ?_)),
      fun ⟨x, hx⟩ => ?_⟩
    · have h := congrArg (fun s => (s e).1) ((N i).isInternal.injective
        ((key i z).trans ((congrArg (fun y => y.1 i) hzw).trans (key i w).symm)))
      simp only [DirectSum.map_apply] at h
      exact h
    · change x ∈ ⨆ e, F.elements e at hx
      induction hx using AddSubgroup.iSup_induction' with
      | hp e y hy =>
        exact ⟨DirectSum.of _ e ⟨⟨y, AddSubgroup.mem_iSup_of_mem e hy⟩, hy⟩,
          DirectSum.coeAddMonoidHom_of _ _ _⟩
      | h1 => exact ⟨0, map_zero _⟩
      | hadd y z hy hz hy' hz' =>
        obtain ⟨a, ha⟩ := hy'
        obtain ⟨b, hb⟩ := hz'
        exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  smul_mem ha hx := F.smul_mem ha hx
  d := F.spanD
  d_mem hx := F.d_mem hx
  d_d x := Subtype.ext (funext fun i => (restrictScalars (ψ i) (N i)).d_d (x.1 i))
  d_smul x ha := Subtype.ext (funext fun i => (restrictScalars (ψ i) (N i)).d_smul (x.1 i) ha)

/-- The member at one index. -/
noncomputable def eval (i : I) : F.toDGModule ⟶ restrictScalars (ψ i) (N i) where
  toLinearMap := (LinearMap.proj i).comp F.span.subtype
  map_mem hx := F.mem hx i
  map_d _ := rfl

/-- A family in one of the groups is an element of that degree. -/
theorem exists_mem_deg {e : ℤ} {x : FamilyCarrier ψ N} (hx : x ∈ F.elements e) :
    ∃ y ∈ F.toDGModule.deg e, ∀ i, (F.eval i).toLinearMap y = x i :=
  ⟨⟨x, AddSubgroup.mem_iSup_of_mem e hx⟩, hx, fun _ => rfl⟩

end Family

end DerivedGeometry.DGModule
