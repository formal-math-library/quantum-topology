import Canon.DerivedGeometry.DG.DifferentialsMap
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.QuasiIsomorphism

/-!
# The differentials of homotopic maps

A path `H : B → A ⊗ Ω(Δ¹)` of maps of commutative dg algebras gives a path of maps of their first
neighbourhoods of the diagonal: the product of two paths of differentials vanishes, as that of two
differentials does.  So over a ring that contains `ℚ` the maps of differentials at its two ends
agree on homology, and a quasi-isomorphism of semifree algebras, which has an inverse up to paths,
induces one of the differentials.

## Main results

* `DerivedGeometry.DG.differentialsMap_sub_mem_boundaries`: the maps of differentials of homotopic
  maps agree on homology;
* `DerivedGeometry.DG.differentialsMap_bijective_on_homology`: the differentials of semifree
  algebras are invariant under quasi-isomorphisms.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

open PathForms

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-! ### Functoriality -/

theorem differentialsMap_mem (f : A ⟶ B) {n : ℤ} {w : (differentials A).carrier}
    (hw : w ∈ (differentials A).deg n) : differentialsMap f w ∈ (differentials B).deg n := by
  obtain ⟨t, ht, e⟩ := (hw : w.1 ∈ (firstNeighbourhood A).obj.deg n)
  exact ⟨_, (tensorMap f f).hom.map_mem ht, congrArg (neighbourhoodHom f) e⟩

theorem differentialsMap_d (f : A ⟶ B) (w : (differentials A).carrier) :
    differentialsMap f ((differentials A).d w) = (differentials B).d (differentialsMap f w) := by
  obtain ⟨t, ht⟩ := DGQuotient.mk_surjective w.1
  have h : neighbourhoodHom f ((firstNeighbourhood A).obj.d w.1) =
      (firstNeighbourhood B).obj.d (neighbourhoodHom f w.1) :=
    ht ▸ congrArg (DGQuotient.mk (tensor B B).obj (diagonalSquare B)) ((tensorMap f f).hom.map_d t)
  exact Subtype.ext h

theorem differentialsMap_comp_apply (f : A ⟶ B) (g : B ⟶ C) (w : (differentials A).carrier) :
    differentialsMap (f ≫ g) w = differentialsMap g (differentialsMap f w) := by
  obtain ⟨t, ht⟩ := DGQuotient.mk_surjective w.1
  have h : neighbourhoodHom (f ≫ g) w.1 = neighbourhoodHom g (neighbourhoodHom f w.1) := by
    rw [← ht]
    exact congrArg (fun F : tensor A A ⟶ tensor C C =>
      DGQuotient.mk (tensor C C).obj (diagonalSquare C) (F.hom.toAlgHom t)) (tensorMap_comp f f g g)
  exact Subtype.ext h

theorem differentialsMap_id_apply (w : (differentials A).carrier) :
    differentialsMap (𝟙 A) w = w := by
  obtain ⟨t, ht⟩ := DGQuotient.mk_surjective w.1
  have h : neighbourhoodHom (𝟙 A) w.1 = w.1 := by
    rw [← ht]
    exact congrArg (fun F : tensor A A ⟶ tensor A A =>
      DGQuotient.mk (tensor A A).obj (diagonalSquare A) (F.hom.toAlgHom t)) tensorMap_id
  exact Subtype.ext h

/-! ### Paths of first neighbourhoods -/

theorem neighbourhood_mul_eq_zero {x y : (firstNeighbourhood A).obj.carrier}
    (hx : (augmentation A).hom.toAlgHom x = 0) (hy : (augmentation A).hom.toAlgHom y = 0) :
    x * y = 0 := by
  obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective x
  obtain ⟨y, rfl⟩ := DGQuotient.mk_surjective y
  exact (map_mul (DGQuotient.mk _ _) x y).symm.trans
    (DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare A hx hy))

/-- The product of two paths of differentials vanishes. -/
theorem path_mul_eq_zero {p q : (PathForms.obj (firstNeighbourhood A)).obj.carrier}
    (hp : (PathForms.map (augmentation A)).hom.toAlgHom p = 0)
    (hq : (PathForms.map (augmentation A)).hom.toAlgHom q = 0) : p * q = 0 := by
  let E := augmentation A ≫ zeroSection A
  have haug (a) : (augmentation A).hom.toAlgHom (a - E.hom.toAlgHom a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (congrArg (fun f : A ⟶ A => f.hom.toAlgHom ((augmentation A).hom.toAlgHom a))
      (augmentation_zeroSection A)).symm
  have hE (x) (hx : (PathForms.map (augmentation A)).hom.toAlgHom x = 0) :
      x = x - (PathForms.map E).hom.toAlgHom x := by
    have h : PathForms.map E = PathForms.map (augmentation A) ≫ PathForms.map (zeroSection A) := by
      rw [← tensorMap_comp, Category.comp_id]
    rw [h, eq_comm, sub_eq_self]
    exact (congrArg (PathForms.map (zeroSection A)).hom.toAlgHom hx).trans (map_zero _)
  have hpure (a) (w : PolynomialForm k 1) : PathForms.pure (firstNeighbourhood A) a w -
      (PathForms.map E).hom.toAlgHom (PathForms.pure _ a w) =
        PathForms.pure _ (a - E.hom.toAlgHom a) w := by
    rw [PathForms.map_pure, PathForms.pure, PathForms.pure, ← map_sub, ← TensorProduct.sub_tmul]
    rfl
  rw [hE p hp, hE q hq]
  clear hp hq
  induction p using path_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, add_sub_add_comm, add_mul, hx, hy, add_zero]
  | hpure i j a w ha hw =>
    induction q using path_induction with
    | h0 => simp
    | hadd x y hx hy => rw [map_add, add_sub_add_comm, mul_add, hx, hy, add_zero]
    | hpure i' j' a' w' ha' hw' =>
      rw [hpure, hpure, pure_mul_pure _ w' hw (sub_mem ha' (E.hom.map_mem ha')),
        neighbourhood_mul_eq_zero (haug a) (haug a'), PathForms.pure, TensorProduct.zero_tmul,
        map_zero, smul_zero]

variable (H : B ⟶ PathForms.obj A)

/-- A path of maps of algebras on the tensor square, with values in the first neighbourhood. -/
noncomputable def squarePath : tensor B B ⟶ PathForms.obj (firstNeighbourhood A) :=
  tensorDesc (H ≫ PathForms.map (zeroSection A)) (H ≫ PathForms.map (derivationSection A))

theorem map_augmentation_squarePath (x : (tensor B B).obj.carrier) :
    (PathForms.map (augmentation A)).hom.toAlgHom ((squarePath H).hom.toAlgHom x) =
      H.hom.toAlgHom (mulHom B x) := by
  have hid (s : A ⟶ firstNeighbourhood A) (hs : s ≫ augmentation A = 𝟙 A) :
      (H ≫ PathForms.map s) ≫ PathForms.map (augmentation A) = H := by
    rw [Category.assoc, ← tensorMap_comp, hs, Category.comp_id, tensorMap_id, Category.comp_id]
  have h : squarePath H ≫ PathForms.map (augmentation A) = multiplication B ≫ H := by
    refine tensor_hom_ext ?_ ?_
    · rw [← Category.assoc, squarePath, tensorLeft_tensorDesc, hid _ (augmentation_zeroSection A),
        ← Category.assoc]
      exact (congrArg (· ≫ H) (augmentation_zeroSection B)).symm
    · rw [← Category.assoc, squarePath, tensorRight_tensorDesc,
        hid _ (augmentation_derivationSection A), ← Category.assoc]
      exact (congrArg (· ≫ H) (augmentation_derivationSection B)).symm
  exact congrArg (fun f : tensor B B ⟶ PathForms.obj A => f.hom.toAlgHom x) h

theorem squarePath_eq_zero {x : (tensor B B).obj.carrier} (hx : x ∈ diagonalSquare B) :
    (squarePath H).hom.toAlgHom x = 0 := by
  rw [mem_diagonalSquare] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hz
    rw [map_mul]
    exact path_mul_eq_zero (by rw [map_augmentation_squarePath, hx, map_zero])
      (by rw [map_augmentation_squarePath, hy, map_zero])
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

/-- The map of first neighbourhoods along a path of maps. -/
noncomputable def neighbourhoodPath :
    (firstNeighbourhood B).obj.carrier →ₐ[k] (PathForms.obj (firstNeighbourhood A)).obj.carrier :=
  (diagonalSquare B).ringCon.liftₐ (squarePath H).hom.toAlgHom fun x y h =>
    (RingCon.ker_apply _).2 (sub_eq_zero.1 ((map_sub _ x y).symm.trans
      (squarePath_eq_zero H ((TwoSidedIdeal.rel_iff _ _ _).1 h))))

theorem neighbourhoodPath_mem {n : ℤ} {x : (firstNeighbourhood B).obj.carrier}
    (hx : x ∈ (firstNeighbourhood B).obj.deg n) :
    neighbourhoodPath H x ∈ (PathForms.obj (firstNeighbourhood A)).obj.deg n := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact (squarePath H).hom.map_mem hx

theorem neighbourhoodPath_d (x : (firstNeighbourhood B).obj.carrier) :
    neighbourhoodPath H ((firstNeighbourhood B).obj.d x) =
      (PathForms.obj (firstNeighbourhood A)).obj.d (neighbourhoodPath H x) := by
  obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective x
  exact (squarePath H).hom.map_d x

/-- Its ends are the maps of first neighbourhoods at the ends of the path. -/
theorem eval_neighbourhoodPath (v : Fin 2) (x : (firstNeighbourhood B).obj.carrier) :
    (eval (firstNeighbourhood A) v).hom.toAlgHom (neighbourhoodPath H x) =
      neighbourhoodHom (H ≫ eval A v) x := by
  obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective x
  have hs (s : A ⟶ firstNeighbourhood A) : (H ≫ PathForms.map s) ≫ eval (firstNeighbourhood A) v =
      (H ≫ eval A v) ≫ s :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun y => eval_map s v _))
  have h : squarePath H ≫ eval (firstNeighbourhood A) v =
      tensorMap (H ≫ eval A v) (H ≫ eval A v) ≫ toNeighbourhood A := by
    refine tensor_hom_ext ?_ ?_
    · rw [← Category.assoc, squarePath, tensorLeft_tensorDesc, ← Category.assoc,
        tensorLeft_tensorMap, hs, Category.assoc, Category.assoc]
      rfl
    · rw [← Category.assoc, squarePath, tensorRight_tensorDesc, ← Category.assoc,
        tensorRight_tensorMap, hs, Category.assoc, Category.assoc]
      rfl
  exact congrArg (fun f : tensor B B ⟶ firstNeighbourhood A => f.hom.toAlgHom x) h

/-! ### Homology -/

/-- The differential of the underlying complex, on elements. -/
theorem coe_toChainComplex_d (A : DGAlgCat.{u} k) {i j : ℤ} (h : j + 1 = i) (x : A.deg i) :
    ((A.toChainComplex.d i j).hom x : A.deg j).1 = A.d x.1 := by
  subst h
  simp only [DGAlgCat.toChainComplex, ChainComplex.of_d]
  rfl

variable [Algebra ℚ k]

/-- **Homotopic maps of algebras agree on the homology of the differentials.** -/
theorem differentialsMap_sub_mem_boundaries {n : ℤ} {w : (differentials B).carrier}
    (hw : w ∈ (differentials B).cycles n) :
    differentialsMap (H ≫ eval A 1) w - differentialsMap (H ≫ eval A 0) w ∈
      (differentials A).boundaries n := by
  let x : (firstNeighbourhood B).obj.carrier := w.1
  have hx : x ∈ (firstNeighbourhood B).obj.deg n := hw.1
  have hdx : (firstNeighbourhood B).obj.d x = 0 := congrArg Subtype.val hw.2
  obtain ⟨c, hc, e⟩ := exists_eval_one_eq (neighbourhoodPath_mem H hx)
    (by rw [← neighbourhoodPath_d, hdx, map_zero])
  rw [eval_neighbourhoodPath, eval_neighbourhoodPath] at e
  let a := (augmentation A).hom.toAlgHom c
  have hax : (augmentation B).hom.toAlgHom x = 0 := w.2
  have hda : A.obj.d a = 0 := by
    have h := congrArg (augmentation A).hom.toAlgHom e
    rw [map_add, augmentation_neighbourhoodHom, augmentation_neighbourhoodHom, hax, map_zero,
      map_zero, zero_add, (augmentation A).hom.map_d] at h
    exact h.symm
  have haug : (augmentation A).hom.toAlgHom ((zeroSection A).hom.toAlgHom a) = a :=
    congrArg (fun f : A ⟶ A => f.hom.toAlgHom a) (augmentation_zeroSection A)
  refine ⟨⟨c - (zeroSection A).hom.toAlgHom a, ?_⟩, ?_, Subtype.ext ?_⟩
  · exact (map_sub (augmentation A).hom.toAlgHom _ _).trans (sub_eq_zero.2 haug.symm)
  · exact sub_mem hc ((zeroSection A).hom.map_mem ((augmentation A).hom.map_mem hc))
  · refine (map_sub (firstNeighbourhood A).obj.d _ _).trans ?_
    rw [← (zeroSection A).hom.map_d, hda, map_zero, sub_zero]
    exact (sub_eq_of_eq_add' e).symm

/-- **The differentials of semifree algebras are invariant under quasi-isomorphisms**: the map of
differentials of a quasi-isomorphism is bijective on homology. -/
theorem differentialsMap_bijective_on_homology {φ : B ⟶ A} (hB : IsSemifree B) (hA : IsSemifree A)
    (hφ : DGAlgCat.IsQuasiIso φ.hom) (n : ℤ) :
    (∀ w ∈ (differentials A).cycles n, ∃ v ∈ (differentials B).cycles n,
      differentialsMap φ v - w ∈ (differentials A).boundaries n) ∧
    ∀ v ∈ (differentials B).cycles n, differentialsMap φ v ∈ (differentials A).boundaries n →
      v ∈ (differentials B).boundaries n := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hB
  have hq (m : ℤ) := (HomologicalComplex.moduleCat_quasiIsoAt_iff (DGAlgCat.Hom.toChainMap φ.hom)
    (m + 1) m (m - 1) (ChainComplex.prev ℤ m) (ChainComplex.next ℤ m)).1 (hφ.quasiIsoAt m)
  obtain ⟨g, H, h₀, h₁, gi, gs⟩ := exists_quasiInverse (φ := φ) GA
    (fun m b hb hdb a ha e => by
      obtain ⟨c, hc⟩ := (hq m).2 (⟨b, hb⟩ : B.obj.deg m) (⟨a, ha⟩ : A.obj.deg (m + 1))
        (Subtype.ext ((coe_toChainComplex_d B.obj (sub_add_cancel m 1) _).trans hdb))
        (Subtype.ext (e.trans (coe_toChainComplex_d A.obj rfl ⟨a, ha⟩).symm))
      exact ⟨_, (show B.obj.deg (m + 1) from c).2,
        (coe_toChainComplex_d B.obj rfl _).symm.trans (congrArg Subtype.val hc).symm⟩)
    (fun m a ha hda => by
      obtain ⟨b, c, hb, e⟩ := (hq m).1 (⟨a, ha⟩ : A.obj.deg m)
        (Subtype.ext ((coe_toChainComplex_d A.obj (sub_add_cancel m 1) _).trans hda))
      exact ⟨_, (show B.obj.deg m from b).2,
        (coe_toChainComplex_d B.obj (sub_add_cancel m 1) _).symm.trans (congrArg Subtype.val hb),
        _, (show A.obj.deg (m + 1) from c).2,
        (congrArg Subtype.val e).trans (congrArg (_ + ·) (coe_toChainComplex_d A.obj rfl _))⟩)
  obtain ⟨g', H', h₀', h₁', -⟩ := exists_quasiInverse GB gi gs
  have hcyc {S T : CommDGAlgCat.{u} k} (f : S ⟶ T) {v} (hv : v ∈ (differentials S).cycles n) :
      differentialsMap f v ∈ (differentials T).cycles n :=
    ⟨differentialsMap_mem f hv.1, (differentialsMap_d f v).symm.trans
      ((congrArg (differentialsMap f) hv.2).trans (map_zero _))⟩
  have hbd {S T : CommDGAlgCat.{u} k} (f : S ⟶ T) {v} (hv : v ∈ (differentials S).boundaries n) :
      differentialsMap f v ∈ (differentials T).boundaries n := by
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨differentialsMap f u, differentialsMap_mem f hu, (differentialsMap_d f u).symm⟩
  have hA {w} (hw : w ∈ (differentials A).cycles n) :
      w - differentialsMap φ (differentialsMap g w) ∈ (differentials A).boundaries n := by
    have h := differentialsMap_sub_mem_boundaries H hw
    rwa [h₀, h₁, differentialsMap_id_apply, differentialsMap_comp_apply] at h
  have hB {v} (hv : v ∈ (differentials B).cycles n) :
      v - differentialsMap g (differentialsMap g' v) ∈ (differentials B).boundaries n := by
    have h := differentialsMap_sub_mem_boundaries H' hv
    rwa [h₀', h₁', differentialsMap_id_apply, differentialsMap_comp_apply] at h
  refine ⟨fun w hw => ⟨differentialsMap g w, hcyc g hw, ?_⟩, fun v hv hφv => ?_⟩
  · have h := neg_mem (hA hw)
    rwa [neg_sub] at h
  · have hgy := hB hv
    have hφ : differentialsMap φ (differentialsMap g (differentialsMap g' v)) ∈
        (differentials A).boundaries n := by
      have h := sub_mem hφv (hbd φ hgy)
      rwa [map_sub, sub_sub_cancel] at h
    have hy := add_mem (hA (hcyc g' hv)) hφ
    rw [sub_add_cancel] at hy
    have h := add_mem hgy (hbd g hy)
    rwa [sub_add_cancel] at h

end DerivedGeometry.DG
