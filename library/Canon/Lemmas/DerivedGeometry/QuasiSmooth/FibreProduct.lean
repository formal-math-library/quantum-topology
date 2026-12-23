import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan

/-!
# The strict fibre product of commutative dg algebras

For `f : X → Z` and `g : Y → Z` the pairs with equal images form a commutative dg algebra.

* `CommDGAlgCat.fibreProduct f g`, with `fibreFst` and `fibreSnd`;
* `CommDGAlgCat.fibreLift`: the map into it given by two compatible maps.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {X Y Z : CommDGAlgCat.{v} k} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The pairs with equal images. -/
abbrev FibreCarrier : Subalgebra k (X.obj.carrier × Y.obj.carrier) :=
  AlgHom.equalizer (f.hom.toAlgHom.comp (AlgHom.fst k _ _))
    (g.hom.toAlgHom.comp (AlgHom.snd k _ _))

variable {f g} in
theorem mem_fibreCarrier {x : X.obj.carrier × Y.obj.carrier} :
    x ∈ FibreCarrier f g ↔ f.hom.toAlgHom x.1 = g.hom.toAlgHom x.2 :=
  Iff.rfl

/-- The pairs of homogeneous elements of degree `n`. -/
def fibreDeg (n : ℤ) : Submodule k (FibreCarrier f g) :=
  ((X.obj.deg n).prod (Y.obj.deg n)).comap (FibreCarrier f g).val.toLinearMap

instance fibreDeg.gradedMonoid : SetLike.GradedMonoid (fibreDeg f g) where
  one_mem := ⟨SetLike.one_mem_graded X.obj.deg, SetLike.one_mem_graded Y.obj.deg⟩
  mul_mem _ _ _ _ ha hb := ⟨SetLike.mul_mem_graded ha.1 hb.1, SetLike.mul_mem_graded ha.2 hb.2⟩

/-- The component of degree `n` of a pair. -/
noncomputable def fibreComponent (n : ℤ) : FibreCarrier f g →ₗ[k] FibreCarrier f g where
  toFun x := ⟨(decompose X.obj.deg x.1.1 n, decompose Y.obj.deg x.1.2 n), by
    rw [mem_fibreCarrier, map_decompose, map_decompose, mem_fibreCarrier.1 x.2]⟩
  map_add' x y := Subtype.ext (Prod.ext (by simp [decompose_add]) (by simp [decompose_add]))
  map_smul' c x := Subtype.ext (Prod.ext (by simp [decompose_smul, DirectSum.smul_apply])
    (by simp [decompose_smul, DirectSum.smul_apply]))

theorem fibreComponent_of_mem {n m : ℤ} {x : FibreCarrier f g} (hx : x ∈ fibreDeg f g m) :
    fibreComponent f g n x = if m = n then x else 0 := by
  refine Subtype.ext ?_
  split_ifs with h
  · subst h
    exact Prod.ext (decompose_of_mem_same _ hx.1) (decompose_of_mem_same _ hx.2)
  · exact Prod.ext (decompose_of_mem_ne _ hx.1 h) (decompose_of_mem_ne _ hx.2 h)

theorem isInternal_fibreDeg : DirectSum.IsInternal (fibreDeg f g) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (m) (_ : m ≠ n), fibreDeg f g m) ≤ LinearMap.ker (fibreComponent f g n) :=
      iSup₂_le fun m hm y hy => by
        rw [LinearMap.mem_ker, fibreComponent_of_mem f g hy, if_neg hm]
    have h := LinearMap.mem_ker.1 (hle hx')
    rwa [fibreComponent_of_mem f g hx, if_pos rfl] at h
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    let s := (decompose X.obj.deg x.1.1).support ∪ (decompose Y.obj.deg x.1.2).support
    have hx : x = ∑ n ∈ s, fibreComponent f g n x := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · rw [AddSubmonoidClass.coe_finsetSum, Prod.fst_sum]
        show x.1.1 = ∑ n ∈ s, (decompose X.obj.deg x.1.1 n : X.obj.carrier)
        conv_lhs => rw [← sum_support_decompose X.obj.deg x.1.1]
        exact Finset.sum_subset Finset.subset_union_left fun n _ hn => by
          simp [DFinsupp.notMem_support_iff.1 hn]
      · rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]
        show x.1.2 = ∑ n ∈ s, (decompose Y.obj.deg x.1.2 n : Y.obj.carrier)
        conv_lhs => rw [← sum_support_decompose Y.obj.deg x.1.2]
        exact Finset.sum_subset Finset.subset_union_right fun n _ hn => by
          simp [DFinsupp.notMem_support_iff.1 hn]
    rw [hx]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n ⟨SetLike.coe_mem _, SetLike.coe_mem _⟩

noncomputable instance fibreDeg.gradedAlgebra : GradedAlgebra (fibreDeg f g) :=
  { fibreDeg.gradedMonoid f g with
    toDecomposition := (isInternal_fibreDeg f g).chooseDecomposition }

/-- The componentwise differential. -/
def fibreD : FibreCarrier f g →ₗ[k] FibreCarrier f g where
  toFun x := ⟨(X.obj.d x.1.1, Y.obj.d x.1.2), by
    rw [mem_fibreCarrier, f.hom.map_d, g.hom.map_d, mem_fibreCarrier.1 x.2]⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add X.obj.d _ _) (map_add Y.obj.d _ _))
  map_smul' c x := Subtype.ext (Prod.ext (map_smul X.obj.d c _) (map_smul Y.obj.d c _))

/-- The fibre product of commutative dg algebras. -/
noncomputable def fibreProduct : CommDGAlgCat.{v} k where
  obj :=
    { carrier := FibreCarrier f g
      deg := fibreDeg f g
      d := fibreD f g
      d_mem := fun hx => ⟨X.obj.d_mem hx.1, Y.obj.d_mem hx.2⟩
      d_d := fun _ => Subtype.ext (Prod.ext (X.obj.d_d _) (Y.obj.d_d _))
      d_mul := fun {_ _} y hx =>
        Subtype.ext (Prod.ext (X.obj.d_mul y.1.1 hx.1) (Y.obj.d_mul y.1.2 hx.2)) }
  property := fun hx hy => Subtype.ext (Prod.ext (X.property hx.1 hy.1) (Y.property hx.2 hy.2))

/-- The first projection. -/
noncomputable def fibreFst : fibreProduct f g ⟶ X :=
  ObjectProperty.homMk
    { toAlgHom := (AlgHom.fst k _ _).comp (FibreCarrier f g).val
      map_mem := fun hx => hx.1
      map_d := fun _ => rfl }

/-- The second projection. -/
noncomputable def fibreSnd : fibreProduct f g ⟶ Y :=
  ObjectProperty.homMk
    { toAlgHom := (AlgHom.snd k _ _).comp (FibreCarrier f g).val
      map_mem := fun hx => hx.2
      map_d := fun _ => rfl }

variable {f g}

/-- An element of the fibre product from a pair with equal images. -/
def fibreMk (x : X.obj.carrier) (y : Y.obj.carrier)
    (h : f.hom.toAlgHom x = g.hom.toAlgHom y) : (fibreProduct f g).obj.carrier :=
  (⟨(x, y), h⟩ : FibreCarrier f g)

theorem fibreFst_mk (x : X.obj.carrier) (y : Y.obj.carrier)
    (h : f.hom.toAlgHom x = g.hom.toAlgHom y) :
    (fibreFst f g).hom.toAlgHom (fibreMk x y h) = x := rfl

theorem fibreSnd_mk (x : X.obj.carrier) (y : Y.obj.carrier)
    (h : f.hom.toAlgHom x = g.hom.toAlgHom y) :
    (fibreSnd f g).hom.toAlgHom (fibreMk x y h) = y := rfl

theorem fibreMk_mem {n : ℤ} {x : X.obj.carrier} {y : Y.obj.carrier}
    (h : f.hom.toAlgHom x = g.hom.toAlgHom y) (hx : x ∈ X.obj.deg n) (hy : y ∈ Y.obj.deg n) :
    fibreMk x y h ∈ (fibreProduct f g).obj.deg n :=
  ⟨hx, hy⟩

theorem fibre_ext {p q : (fibreProduct f g).obj.carrier}
    (h₁ : (fibreFst f g).hom.toAlgHom p = (fibreFst f g).hom.toAlgHom q)
    (h₂ : (fibreSnd f g).hom.toAlgHom p = (fibreSnd f g).hom.toAlgHom q) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The map into the fibre product given by two maps with equal composites. -/
noncomputable def fibreLift {W : CommDGAlgCat.{v} k} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) : W ⟶ fibreProduct f g :=
  ObjectProperty.homMk
    { toAlgHom := (a.hom.toAlgHom.prod b.hom.toAlgHom).codRestrict (FibreCarrier f g)
        fun w => congrArg (fun φ : W ⟶ Z => φ.hom.toAlgHom w) h
      map_mem := fun hw => ⟨a.hom.map_mem hw, b.hom.map_mem hw⟩
      map_d := fun w => Subtype.ext (Prod.ext (a.hom.map_d w) (b.hom.map_d w)) }

theorem fibreFst_lift {W : CommDGAlgCat.{v} k} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g)
    (w : W.obj.carrier) :
    (fibreFst f g).hom.toAlgHom ((fibreLift a b h).hom.toAlgHom w) = a.hom.toAlgHom w := rfl

theorem fibreSnd_lift {W : CommDGAlgCat.{v} k} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g)
    (w : W.obj.carrier) :
    (fibreSnd f g).hom.toAlgHom ((fibreLift a b h).hom.toAlgHom w) = b.hom.toAlgHom w := rfl

end CommDGAlgCat
