/-
The Segal condition for the simplicial set of finite families of locally presentable linear
categories.
-/
import Canon.Lemmas.PrOperad.CellMap.Cylinder
import Canon.Bridge.Proofs.FactorizationHomology.Products.Diagonal
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.PiLift

/-!
# The families of categories form a symmetric monoidal infinity-category

The fibre of `PrOp k` over the pointed set with `n` points is the `n`-fold product of the fibre
over one point, by the projections of a family to its members, and these are associated to the
edges `ρ^i`.

## Main results

* `FactorizationHomology.Bridge.exists_segal_isIso`: the fibre over `n` points is a product.
* `FactorizationHomology.Bridge.isSymmetricMonoidal_proj`: `PrOp k` is a symmetric monoidal
  infinity-category over pointed finite sets.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory PrTensor PrTensor.PrOp.Fam InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {n : ℕ} {K : SSet.{w + 2}}

/-- A chain of pointed sets with `n` points along which the indices are kept is constant. -/
theorem nFin_eq_const_of_val {m : ℕ} (G : ComposableArrows FinPtd.{w + 2} m)
    (h₁ : ∀ i, (G.obj i).card = n)
    (h₂ : ∀ {i j} (f : i ⟶ j) (x), (G.map f x).map Fin.val = some x.val) :
    G = (CategoryTheory.Functor.const _).obj (FinPtd.of n) := by
  have key : ∀ {A B : FinPtd.{w + 2}} (hA : A = FinPtd.of n) (hB : B = FinPtd.of n) (f : A ⟶ B),
      (∀ x, (f x).map Fin.val = some x.val) → f = eqToHom hA ≫ 𝟙 _ ≫ eqToHom hB.symm := by
    intro A B hA hB f hf
    subst hA hB
    funext x
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 (hf x)
    rw [hy, eqToHom_refl, Category.id_comp, Category.id_comp]
    exact congrArg some (Fin.ext hyx)
  exact CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (h₁ i))
    fun i j f => key (ULift.ext _ _ (h₁ i)) (ULift.ext _ _ (h₁ j)) _ (h₂ f)

/-- The maps of a constant chain of pointed sets keep the indices. -/
theorem map_val_of_eq_const {m : ℕ} {G : ComposableArrows FinPtd.{w + 2} m}
    (h : G = (CategoryTheory.Functor.const _).obj (FinPtd.of n)) {i j : Fin (m + 1)} (f : i ⟶ j)
    (x : Fin (G.obj i).card) : (G.map f x).map Fin.val = some x.val := by
  subst h
  rfl

/-- The data of a map over the pointed set with `n` points lie over it. -/
theorem isDiag_ofHom (F : K ⟶ PrOp.{w} k) (hF : F ≫ PrOp.proj k = SSet.const (NFin.pt n)) :
    IsDiag n (CellMap.ofHom F) := by
  constructor
  · intro a
    have h : (PrOp.proj k).app (op ⦋0⦌) (F.app _ a) = NFin.pt n :=
      (congrArg (fun φ : K ⟶ NFin => φ.app (op ⦋0⦌) a) hF).trans
        (InfinityCat.const_app_vertex (X := K) (NFin.pt n) a)
    exact congrArg (fun G : ComposableArrows FinPtd.{w + 2} 0 => (G.obj 0).card) h
  · intro a b e i
    have h : (PrOp.proj k).app (op ⦋1⦌) ((CellMap.ofHom F).toHom.app _ e.edge) =
        (SSet.const (NFin.pt n) : K ⟶ NFin.{w + 2}).app (op ⦋1⦌) e.edge := by
      rw [CellMap.toHom_ofHom]
      exact congrArg (fun φ : K ⟶ NFin => φ.app (op ⦋1⦌) e.edge) hF
    rw [CellMap.toHom_app_edge, PrOp.proj_app_edge] at h
    exact map_val_of_eq_const (m := 1) h (homOfLE (Fin.zero_le (1 : Fin 2))) i

/-- The map of data of `n` categories lies over the pointed set with `n` points. -/
theorem toHom_prodMap_proj (Q : Fin n → LinData k K) :
    (prodMap Q).toHom ≫ PrOp.proj k = SSet.const (NFin.pt n) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine nFin_eq_const_of_val (m := d.unop.len) _ (fun i => rfl) fun {i j} f x => ?_
  change (((CoherentNerve.underlying (OrderData.toFunctor
    ((prodMap Q).simplexData (n := d.unop.len) σ))).map
    (CoherentNerve.edgePath (ULift.up i) (ULift.up j) _)).1.1 (some x)).map Fin.val = some x.val
  rw [congrArg (fun φ => φ.1.1 (some x)) (CellMap.underlying_toFunctor_map
    ((prodMap Q).simplexData (n := d.unop.len) σ) (i := ULift.up i) (j := ULift.up j)
      (show i ≤ j from leOfHom f))]
  rfl

/-- Projections of families have universal coordinates. -/
theorem isUniversalHom_proj (X : PrOp.Fam.{w} k) (i : Fin X.1) :
    IsUniversalHom (Hom.proj X i) := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  let s₀ : {a : Fin X.1 // Hom.index (Hom.proj X i) a = some 0} :=
    ⟨i, Hom.index_proj_self X i⟩
  have hs : ∀ s : {a : Fin X.1 // Hom.index (Hom.proj X i) a = some 0}, s = s₀ := fun s => by
    refine Subtype.ext (by_contra fun h : s.1 ≠ i => ?_)
    have h' := s.2
    rw [Hom.index_proj_of_ne X h] at h'
    cases h'
  have hne := fun s : {a : Fin X.1 // Hom.index (Hom.proj X i) a = some 0} =>
    nonempty_carrier (X.2 s.1)
  let x : ∀ s : {a : Fin X.1 // Hom.index (Hom.proj X i) a = some 0}, (X.2 s.1).carrier :=
    fun s => (hne s).some
  let T := Pi.eval (fun s : {a : Fin X.1 // Hom.index (Hom.proj X i) a = some 0} =>
    (X.2 s.1).carrier) s₀
  have e : PrTensor.single x s₀ ⋙ T = 𝟭 _ := single_comp_eval_self x s₀
  have e' : T ⋙ PrTensor.single x s₀ = 𝟭 _ := Functor.pi_ext _ _ fun s => by
    obtain rfl := hs s
    rw [Functor.assoc, single_comp_eval_self]
    rfl
  refine ⟨T, IsUniversal.of_equivalence (CategoryTheory.Equivalence.mk T (PrTensor.single x s₀)
    (eqToIso e'.symm) (eqToIso e)) fun D G => ?_, rfl⟩
  change IsTested _ G ↔ IsTested _ (T ⋙ G)
  rw [isTested_pi_iff]
  refine ⟨fun h s y => ?_, fun h => ?_⟩
  · obtain rfl := hs s
    rw [← Functor.assoc, single_comp_eval_self]
    exact h
  · have h' := h s₀ x
    rw [← Functor.assoc, e] at h'
    exact h'

/-- Projections to a member commute with morphisms that treat every member by itself. -/
theorem proj_comp_piHom {C D : Fin n → Pr.{w, w, w+1} k}
    (F : ∀ i, (C i).carrier ⥤ (D i).carrier) (hF : ∀ i, Canon.IsCocontinuousLinear k (F i))
    (i : Fin n) :
    Hom.proj (PrOp.Fam.of C) i ≫
        (piHom (C := fun _ : Fin 1 => C i) (D := fun _ => D i) (fun _ => F i) fun _ => hF i) =
      piHom F hF ≫ Hom.proj (PrOp.Fam.of D) i := by
  refine Hom.ext' (funext fun a => ?_) (Functor.pi_ext _ _ fun j => rfl)
  have key : ∀ o : Option (Fin 1), o.bind some = o := fun o => by cases o <;> rfl
  exact (Hom.index_comp _ _ a).trans ((key _).trans
    ((Hom.index_comp (piHom F hF) (Hom.proj (PrOp.Fam.of D) i) a).symm))

/-- The data of the projections of families to their `i`-th members. -/
def memberTransf (Q : Fin n → LinData k K) (i : Fin n) :
    Transf ![prodMap Q, prodMap fun _ : Fin 1 => Q i] where
  app a := Hom.proj (PrOp.Fam.of fun j => (Q j).obj a) i
  nat e := eqToHom (proj_comp_piHom (fun j => (Q j).map e)
    (fun j => (Q j).isCocontinuousLinear_map e) i)
  comp {a b c e₀₁ e₁₂ e₀₂} t x := by
    erw [cellApp_eqToHom, cellApp_eqToHom, cellApp_eqToHom]
    funext j
    change 𝟙 _ ≫ ((Q i).cell t).hom.app (x i) =
      ((Q i).cell t).hom.app (x i) ≫ ((Q i).map e₁₂).map (𝟙 _) ≫ 𝟙 _
    simp
    exact (Category.comp_id _).symm

/-- The transformation from data of families to their `i`-th members. -/
def memberHomotopy (Q : Fin n → LinData k K) (i : Fin n) : K ⊗ Δ[1] ⟶ PrOp.{w} k :=
  (memberTransf Q i).toCellMap.toHom

theorem ι₀_memberHomotopy (Q : Fin n → LinData k K) (i : Fin n) :
    SSet.ι₀ ≫ memberHomotopy Q i = (prodMap Q).toHom :=
  (CellMap.toHom_comap _ (endAt K 0)).symm.trans
    (congrArg CellMap.toHom ((memberTransf Q i).comap_endAt_toCellMap 0))

theorem ι₁_memberHomotopy (Q : Fin n → LinData k K) (i : Fin n) :
    SSet.ι₁ ≫ memberHomotopy Q i = (prodMap fun _ : Fin 1 => Q i).toHom :=
  (CellMap.toHom_comap _ (endAt K 1)).symm.trans
    (congrArg CellMap.toHom ((memberTransf Q i).comap_endAt_toCellMap 1))

/-- The slanted edges go to composites with projections. -/
theorem memberHomotopy_slant (Q : Fin n → LinData k K) (i : Fin n) {a b : K _⦋0⦌}
    (e : SSet.Edge a b) :
    (memberHomotopy Q i).app _ (slant e).edge =
      PrOp.edge (Hom.proj (PrOp.Fam.of fun j => (Q j).obj a) i ≫
        (prodMap fun _ : Fin 1 => Q i).map e) :=
  ((memberTransf Q i).toCellMap.toHom_app_edge (slant e)).trans rfl

/-- The transformation to the `i`-th members lies over `ρ^i`. -/
theorem memberHomotopy_proj (Q : Fin n → LinData k K) (i : Fin n) :
    memberHomotopy Q i ≫ PrOp.proj k =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge := by
  have : (NFin.{w + 2}).IsStrictSegal :=
    inferInstanceAs (nerve FinPtd.{w + 2}).IsStrictSegal
  have h₀ : SSet.ι₀ ≫ memberHomotopy Q i ≫ PrOp.proj k =
      SSet.ι₀ ≫ snd K Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge := by
    rw [← Category.assoc, ι₀_memberHomotopy, toHom_prodMap_proj, ι₀_snd_yonedaEquiv_symm,
      (NFin.rho.{w + 2} n i).src_eq]
  have h₁ : SSet.ι₁ ≫ memberHomotopy Q i ≫ PrOp.proj k =
      SSet.ι₁ ≫ snd K Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge := by
    rw [← Category.assoc, ι₁_memberHomotopy, toHom_prodMap_proj, ι₁_snd_yonedaEquiv_symm,
      (NFin.rho.{w + 2} n i).tgt_eq]
  refine hom_ext_of_app_one fun v => ?_
  rcases cylinder_edge_cases v with hv | hv | hv
  · rw [hv]
    exact congrArg (fun φ : K ⟶ NFin.{w + 2} => φ.app _ v.1) h₀
  · rw [hv]
    exact congrArg (fun φ : K ⟶ NFin.{w + 2} => φ.app _ v.1) h₁
  · have hs : v = (slant (SSet.Edge.mk v.1 rfl rfl)).edge :=
      hv.trans (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    rw [hs, NatTrans.comp_app, types_comp_apply, memberHomotopy_slant, PrOp.proj_app_edge]
    have hu : (slant (SSet.Edge.mk v.1 rfl rfl)).edge.2 =
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 2})) :=
      (congrArg Prod.snd hs).symm.trans (congrArg Prod.snd hv)
    refine Eq.trans ?_ ((SSet.yonedaEquiv_symm_app_id _).symm.trans
      (congrArg (fun u => (SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge).app _ u) hu.symm))
    refine congrArg ComposableArrows.mk₁ (funext fun a => ?_)
    rw [Hom.index_comp, Hom.index_proj]
    change (if a = i then some (0 : Fin 1) else none).bind some = FinPtd.rho n i a
    by_cases h : a = i <;> simp [h, FinPtd.rho]

/-- The components of the transformation to the `i`-th members are coCartesian. -/
theorem isCoCartesianTransformation_memberHomotopy (Q : Fin n → LinData k K) (i : Fin n) :
    IsCoCartesianTransformation (PrOp.proj k) (NFin.rho.{w + 2} n i).edge
      (memberHomotopy Q i) := by
  refine ⟨memberHomotopy_proj Q i, fun a => ?_⟩
  have h : SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ memberHomotopy Q i) =
      PrOp.edge (Hom.proj (PrOp.Fam.of fun j => (Q j).obj a) i) := by
    refine Eq.trans ?_ ((memberHomotopy_slant Q i (SSet.Edge.id a)).trans (congrArg PrOp.edge
      ((congrArg (fun m => Hom.proj (PrOp.Fam.of fun j => (Q j).obj a) i ≫ m)
        ((prodMap fun _ : Fin 1 => Q i).map_id a)).trans (Category.comp_id _))))
    refine congrArg (fun u => (memberHomotopy Q i).app _ u)
      (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    change (SSet.const a : Δ[1] ⟶ K).app _ _ = (SSet.Edge.id a).edge
    simp [SSet.const]
    exact congrArg (fun f => K.map (Quiver.Hom.op f) a) (Subsingleton.elim _ _)
  rw [h]
  exact (isUniversalHom_proj (PrOp.Fam.of fun j => (Q j).obj a) i).isCoCartesianEdge

/-- The fibre over `n` points is the `n`-fold product of the fibre over one point, by functors
associated to the edges `ρ^i`. -/
theorem exists_segal_isIso (k : Type w) [CommRing k] (n : ℕ) :
    ∃ F : Fin n → ((fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet.{w + 2}) ⟶
        fibre (PrOp.proj k) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (PrOp.proj k) (NFin.rho n i) (F i)) ∧
        IsIso (Pi.lift F) := by
  let ι := (fibre (PrOp.proj.{w} k) (NFin.pt n)).ι
  obtain ⟨Q, hQ⟩ := exists_prodMap_eq (isDiag_ofHom ι (fibre_ι_comp _ _))
  have hι : (prodMap Q).toHom = ι := by rw [hQ, CellMap.toHom_ofHom]
  let F : Fin n → ((fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet.{w + 2}) ⟶
      fibre (PrOp.proj k) (NFin.pt 1)) := fun i =>
    SSet.Subcomplex.lift (prodMap fun _ : Fin 1 => Q i).toHom
      (range_le_fibre _ _ _ (toHom_prodMap_proj _))
  refine ⟨F, fun i => ⟨memberHomotopy Q i, isCoCartesianTransformation_memberHomotopy Q i,
    (ι₀_memberHomotopy Q i).trans hι,
    (ι₁_memberHomotopy Q i).trans (SSet.Subcomplex.lift_ι _ _).symm⟩, ?_⟩
  -- maps into the fibre over `n` points and their members
  have hcomap : ∀ {L : SSet.{w + 2}} (g : L ⟶ (fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet)),
      g ≫ ι = (prodMap fun j => (Q j).comap g).toHom := by
    intro L g
    rw [← comap_prodMap, CellMap.toHom_comap, hι]
  have hmem : ∀ {L : SSet.{w + 2}} (g : L ⟶ (fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet))
      (i : Fin n), g ≫ F i ≫ (fibre (PrOp.proj.{w} k) (NFin.pt 1)).ι =
        (prodMap fun _ : Fin 1 => (Q i).comap g).toHom := by
    intro L g i
    rw [SSet.Subcomplex.lift_ι, ← CellMap.toHom_comap, comap_prodMap]
  refine isIso_pi_lift_of_bijective _ F (fun d x y h => ?_) (fun d z => ?_)
  · induction d using Opposite.rec with | _ d => ?_
    obtain ⟨gx, rfl⟩ := SSet.yonedaEquiv.surjective x
    obtain ⟨gy, rfl⟩ := SSet.yonedaEquiv.surjective y
    refine congrArg _ ((cancel_mono ι).1 ?_)
    rw [hcomap, hcomap]
    refine congrArg (fun R => (prodMap R).toHom) (funext fun i => ?_)
    have h' : gx ≫ F i = gy ≫ F i := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      exact h i)
    have h'' := congrArg (fun φ => φ ≫ (fibre (PrOp.proj.{w} k) (NFin.pt 1)).ι) h'
    simp only [Category.assoc, hmem] at h''
    exact congrFun (prodMap_injective (CellMap.toHom_injective h'')) 0
  · induction d using Opposite.rec with | _ d => ?_
    choose R hR using fun i => exists_prodMap_eq (isDiag_ofHom (k := k)
      (SSet.yonedaEquiv.symm (z i) ≫ (fibre (PrOp.proj.{w} k) (NFin.pt 1)).ι)
      (n := 1) (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const]))
    have hR₁ : ∀ i, (fun _ : Fin 1 => R i 0) = R i :=
      fun i => funext fun l => congrArg (R i) (Subsingleton.elim _ _)
    let g : Δ[d.len] ⟶ (fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet) :=
      SSet.Subcomplex.lift (prodMap fun i => R i 0).toHom
        (range_le_fibre _ _ _ (toHom_prodMap_proj _))
    have hg : (fun j => (Q j).comap g) = fun i => R i 0 :=
      prodMap_injective (CellMap.toHom_injective
        ((hcomap g).symm.trans (SSet.Subcomplex.lift_ι _ _)))
    refine ⟨SSet.yonedaEquiv g, fun i => ?_⟩
    rw [← SSet.yonedaEquiv_comp]
    refine SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans
      ((cancel_mono (fibre (PrOp.proj.{w} k) (NFin.pt 1)).ι).1 ?_))
    rw [Category.assoc, hmem, congrFun hg i, hR₁ i, hR i, CellMap.toHom_ofHom]

/-- **The Segal condition.** -/
theorem segal_proj (k : Type w) [CommRing k] (n : ℕ) :
    ∃ F : Fin n → ((fibre (PrOp.proj.{w} k) (NFin.pt n) : SSet.{w + 2}) ⟶
        fibre (PrOp.proj k) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (PrOp.proj k) (NFin.rho n i) (F i)) ∧
        IsEquivalence (Pi.lift F) := by
  obtain ⟨F, hF, hiso⟩ := exists_segal_isIso k n
  have : SSet.InnerFibration (PrOp.proj.{w} k) := PrOp.innerFibration_proj
  exact ⟨F, hF, isEquivalence_of_isIso _⟩

/-- **`PrOp k` is a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_proj (k : Type w) [CommRing k] :
    IsSymmetricMonoidal (PrOp.proj.{w} k) :=
  ⟨isCoCartesianFibration_proj k, segal_proj k⟩

end FactorizationHomology.Bridge
