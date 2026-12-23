import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Maps on the homology of dg modules

Maps of dg modules induce maps on homology in every degree, linear or semilinear over homology
in degree zero, and a cycle of a module gives a map out of the homology of the algebra.

## Main definitions

* `DerivedGeometry.DGModule.homologyMapDegree g n`: the map of a map of dg modules;
* `DerivedGeometry.DGModule.homologyMapAlong f g n`: the map of a map semilinear over `f`;
* `DerivedGeometry.DGModule.selfHom φ`: a map of algebras as a map of modules;
* `DerivedGeometry.DGModule.cycleMul M z h`: the map `[a] ↦ [a • z]` of a cycle `z`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

/-- A map of dg algebras, as a map from the source to the restriction of the target. -/
def selfHom {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B) :
    self A ⟶ (self B).restrictScalars φ where
  toLinearMap :=
    { toFun := φ.toAlgHom
      map_add' := map_add φ.toAlgHom
      map_smul' := map_mul φ.toAlgHom }
  map_mem hx := φ.map_mem hx
  map_d := φ.map_d

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} {M N : DGModule A.obj}

/-- The restriction of a map of dg modules to cycles. -/
def cyclesMap (g : M ⟶ N) (n : ℤ) : M.cycles n →+ N.cycles n :=
  (g.toLinearMap.toAddMonoidHom.comp (M.cycles n).subtype).codRestrict (N.cycles n) fun x =>
    ⟨g.map_mem x.2.1, (g.map_d x.1).symm.trans
      ((congrArg g.toLinearMap (show M.d x.1 = 0 from x.2.2)).trans (map_zero _))⟩

/-- The map induced on homology of degree `n` by a map of dg modules. -/
noncomputable def homologyMapDegree (g : M ⟶ N) (n : ℤ) :
    M.homology n →ₗ[CommDGAlgCat.zeroHomology A] N.homology n where
  toFun := QuotientAddGroup.map _ _ (cyclesMap g n) fun x hx => by
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
    exact AddSubgroup.mem_map.2 ⟨g.toLinearMap y, g.map_mem hy,
      (g.map_d y).symm.trans (congrArg g.toLinearMap e)⟩
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (g.toLinearMap.map_smul a.1 x.1))

/-- The map on homology sends the class of a cycle to the class of its image. -/
theorem homologyMapDegree_mk (g : M ⟶ N) (n : ℤ) (x : M.cycles n) :
    homologyMapDegree g n (QuotientAddGroup.mk x) = QuotientAddGroup.mk (cyclesMap g n x) :=
  rfl

/-- The maps on homology compose. -/
theorem homologyMapDegree_comp {P : DGModule A.obj} (g : M ⟶ N) (h : N ⟶ P) (n : ℤ)
    (c : M.homology n) :
    homologyMapDegree (g ≫ h) n c = homologyMapDegree h n (homologyMapDegree g n c) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  rfl

/-- A cycle whose class is zero is a boundary. -/
theorem mk_eq_zero_iff {n : ℤ} (x : M.cycles n) :
    (QuotientAddGroup.mk x : M.homology n) = 0 ↔ ∃ y ∈ M.deg (n + 1), M.d y = x.1 :=
  (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_map

/-- The restriction to cycles of a map semilinear over a map of algebras. -/
def cyclesMapAlong (f : A ⟶ B) {N : DGModule B.obj} (g : M ⟶ N.restrictScalars f.hom) (n : ℤ) :
    M.cycles n →+ N.cycles n :=
  (g.toLinearMap.toAddMonoidHom.comp (M.cycles n).subtype).codRestrict (N.cycles n) fun x =>
    ⟨g.map_mem x.2.1, (g.map_d x.1).symm.trans
      ((congrArg g.toLinearMap (show M.d x.1 = 0 from x.2.2)).trans (map_zero _))⟩

/-- The map induced on homology of degree `n` by a map semilinear over a map `f` of algebras. -/
noncomputable def homologyMapAlong (f : A ⟶ B) {N : DGModule B.obj}
    (g : M ⟶ N.restrictScalars f.hom) (n : ℤ) :
    M.homology n →ₛₗ[(CommDGAlgCat.zeroHomologyMap f).toRingHom] N.homology n where
  toFun := QuotientAddGroup.map _ _ (cyclesMapAlong f g n) fun x hx => by
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
    exact AddSubgroup.mem_map.2 ⟨g.toLinearMap y, g.map_mem hy,
      (g.map_d y).symm.trans (congrArg g.toLinearMap e)⟩
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (g.toLinearMap.map_smul a.1 x.1))

/-- The semilinear map on homology sends the class of a cycle to the class of its image. -/
theorem homologyMapAlong_mk (f : A ⟶ B) {N : DGModule B.obj} (g : M ⟶ N.restrictScalars f.hom)
    (n : ℤ) (x : M.cycles n) :
    homologyMapAlong f g n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (cyclesMapAlong f g n x) :=
  rfl

variable (M)

/-- Multiplication of cycles of the algebra into a fixed cycle of a module. -/
def cyclesMul {m e n : ℤ} (z : M.cycles e) (h : m + e = n) :
    (self A.obj).cycles m →+ M.cycles n :=
  AddMonoidHom.mk' (fun a => ⟨(show A.obj.carrier from a.1) • z.1, h ▸ M.smul_mem a.2.1 z.2.1, by
    show M.d ((show A.obj.carrier from a.1) • z.1) = 0
    rw [M.d_smul z.1 a.2.1, show M.d z.1 = 0 from z.2.2,
      show A.obj.d (show A.obj.carrier from a.1) = 0 from a.2.2]
    simp only [zero_smul, zero_add]
    exact (congrArg _ (smul_zero (show A.obj.carrier from a.1))).trans (smul_zero _)⟩)
    fun a b => Subtype.ext (add_smul (show A.obj.carrier from a.1) (show A.obj.carrier from b.1) z.1)

/-- The map `[a] ↦ [a • z]` on homology given by a cycle `z` of degree `e`. -/
noncomputable def cycleMul {m e n : ℤ} (z : M.cycles e) (h : m + e = n) :
    (self A.obj).homology m →ₗ[CommDGAlgCat.zeroHomology A] M.homology n where
  toFun := QuotientAddGroup.map _ _ (cyclesMul M z h) fun a ha => by
    obtain ⟨b, hb, e'⟩ := AddSubgroup.mem_map.1 ha
    refine AddSubgroup.mem_map.2 ⟨(show A.obj.carrier from b) • z.1, ?_, ?_⟩
    · have h' := M.smul_mem (show b ∈ A.obj.deg (m + 1) from hb) z.2.1
      rwa [show m + 1 + e = n + 1 by omega] at h'
    · rw [M.d_smul z.1 (show b ∈ A.obj.deg (m + 1) from hb), show M.d z.1 = 0 from z.2.2]
      exact (congrArg₂ (· + ·) (congrArg (fun c : A.obj.carrier => c • z.1) e')
        ((congrArg _ (smul_zero (show A.obj.carrier from b))).trans (smul_zero _))).trans
          (add_zero _)
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk
      (Subtype.ext (mul_smul a.1 (show A.obj.carrier from x.1) z.1))

/-- The value of the map of a cycle on the class of a cycle. -/
theorem cycleMul_mk {m e n : ℤ} (z : M.cycles e) (h : m + e = n) (a : (self A.obj).cycles m) :
    cycleMul M z h (QuotientAddGroup.mk a) = QuotientAddGroup.mk (cyclesMul M z h a) :=
  rfl

end DerivedGeometry.DGModule
