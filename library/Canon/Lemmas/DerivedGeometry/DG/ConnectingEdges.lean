import Canon.Lemmas.DerivedGeometry.DG.PairEdgeHomology

/-!
# Connecting elements along edges of maps of pairs

Let `f : X ⟶ Y` be a map of pairs, `m` a cycle of degree zero of the module of `X`, `g` a cycle of
degree zero of its algebra and `w`, `a` of degree one with `d w = g • m` and `d a = f g`.  Then
`f w - a • f m` is a cycle of degree one, the connecting element of `g` and `m` along `f`.  When
the algebra of `Y` has no homology in degree one, maps joined by an edge of maps have homologous
connecting elements.

## Main results

* `DerivedGeometry.exists_interval_primitive`: primitives on the interval;
* `DerivedGeometry.SemifreePair.connecting_sub_mem_boundaries_of_edge`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SimplicialCategory SSet InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A morphism of tuples commutes with the differential of an element whose differential is a
multiple. -/
theorem ModuleTuple.d_onDegree_eq_smul {A B : ModuleTuple.{u} k} (G : A ⟶ B)
    {a : Fin A.index.card} {b : Fin B.index.card} (h : fibre G.indexHom b = {a})
    {r : A.alg.obj.carrier} (hr : r ∈ A.alg.obj.deg 0) (v : (A.obj a).deg 1) (u : (A.obj a).deg 0)
    (hv : (A.obj a).d v.1 = r • u.1) :
    (B.obj b).d (ModuleTuple.onDegree G h 1 v).1 =
      G.algHom.hom.toAlgHom r • (ModuleTuple.onDegree G h 0 u).1 := by
  have hcongr : ∀ {n n' : ℤ} (x : (A.obj a).deg n) (x' : (A.obj a).deg n'), n = n' → x.1 = x'.1 →
      (ModuleTuple.onDegree G h n x).1 = (ModuleTuple.onDegree G h n' x').1 := by
    rintro n _ x x' rfl hx
    rw [Subtype.ext hx]
  exact (ModuleTuple.d_onDegree G h 1 v).trans
    ((hcongr _ ⟨r • u.1, (A.obj a).smul_mem hr u.2⟩ (by norm_num) hv).trans
      (ModuleTuple.onDegree_smul G h 0 hr u))

/-- A constant element stays constant under restriction. -/
theorem SemifreeTuple.restrict_toBaseChange (T : SemifreeTuple k) (a : Fin T.index.card)
    {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (x : (T.obj a).toDGModule.carrier) :
    T.restrict θ a ((T.obj a).toBaseChange ((constIncl T.alg.1).app n).hom x) =
      (T.obj a).toBaseChange ((constIncl T.alg.1).app n').hom x :=
  Finsupp.ext fun i => T.constIncl_map θ ((show (T.obj a).basis →₀ _ from x) i)

/-- A cycle of degree zero of the forms on the interval whose value at one end has a given
primitive is the differential of a form with that value there, and some value at the other end. -/
theorem exists_interval_primitive [Algebra ℚ k] (S : CommDGAlgCat.{u} k)
    {γ : ((tensorForms S).obj (op ⦋1⦌)).obj.carrier}
    (hγ : γ ∈ ((tensorForms S).obj (op ⦋1⦌)).obj.deg 0)
    (hdγ : ((tensorForms S).obj (op ⦋1⦌)).obj.d γ = 0) {a : S.obj.carrier} (ha : a ∈ S.obj.deg 1)
    (hγ₁ : ((tensorForms S).map (SimplexCategory.δ (1 : Fin 2)).op).hom.toAlgHom γ =
      ((constIncl S).app (op ⦋0⦌)).hom.toAlgHom (S.obj.d a)) :
    ∃ α ∈ ((tensorForms S).obj (op ⦋1⦌)).obj.deg 1,
      ((tensorForms S).obj (op ⦋1⦌)).obj.d α = γ ∧
      ((tensorForms S).map (SimplexCategory.δ (1 : Fin 2)).op).hom.toAlgHom α =
        ((constIncl S).app (op ⦋0⦌)).hom.toAlgHom a ∧
      ∃ a' ∈ S.obj.deg 1,
        ((tensorForms S).map (SimplexCategory.δ (0 : Fin 2)).op).hom.toAlgHom α =
          ((constIncl S).app (op ⦋0⦌)).hom.toAlgHom a' := by
  classical
  let c₀ : S.obj ⟶ ((tensorForms S).obj (op ⦋0⦌)).obj := ((constIncl S).app (op ⦋0⦌)).hom
  let c₁ : S.obj ⟶ ((tensorForms S).obj (op ⦋1⦌)).obj := ((constIncl S).app (op ⦋1⦌)).hom
  let ρ (i : Fin 2) : ((tensorForms S).obj (op ⦋1⦌)).obj ⟶ ((tensorForms S).obj (op ⦋0⦌)).obj :=
    ((tensorForms S).map (SimplexCategory.δ i).op).hom
  have hρ : ∀ (i : Fin 2) (r : S.obj.carrier),
      (ρ i).toAlgHom (c₁.toAlgHom r) = c₀.toAlgHom r := fun i r =>
    (congrArg (fun g : S ⟶ (tensorForms S).obj (op ⦋0⦌) => g.hom.toAlgHom r)
      ((constIncl S).naturality (SimplexCategory.δ i).op)).symm
  obtain ⟨c, hc, hc₀, hdc⟩ := exists_horn_primitive (n := 0) S (v := 0) (m := 1)
    (b := γ - c₁.toAlgHom (S.obj.d a))
    (sub_mem hγ (c₁.map_mem (by simpa using S.obj.d_mem ha)))
    (fun j hj => by
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      exact (map_sub (ρ 1).toAlgHom _ _).trans (sub_eq_zero.2 (hγ₁.trans (hρ 1 _).symm)))
    ((map_sub ((tensorForms S).obj (op ⦋1⦌)).obj.d γ _).trans (sub_eq_zero.2 (hdγ.trans
      (((congrArg c₁.toAlgHom (S.obj.d_d a)).trans (map_zero c₁.toAlgHom)).symm.trans
        (c₁.map_d _)))))
  let α : ((tensorForms S).obj (op ⦋1⦌)).obj.carrier := c + c₁.toAlgHom a
  have hα : α ∈ ((tensorForms S).obj (op ⦋1⦌)).obj.deg 1 := add_mem hc (c₁.map_mem ha)
  refine ⟨α, hα, ?_, ?_, ?_⟩
  · refine (map_add ((tensorForms S).obj (op ⦋1⦌)).obj.d c (c₁.toAlgHom a)).trans ?_
    exact (congrArg₂ (· + ·) hdc (c₁.map_d a).symm).trans (sub_add_cancel γ _)
  · refine (map_add (ρ 1).toAlgHom c (c₁.toAlgHom a)).trans ?_
    exact (congrArg₂ (· + ·) (hc₀ 1 (by decide)) (hρ 1 a)).trans (zero_add _)
  obtain ⟨a', ha'⟩ := (DGModule.constIncl_zero_bijective (R := S)).2 ((ρ 0).toAlgHom α)
  refine ⟨(DirectSum.decompose S.obj.deg a' 1).1, (DirectSum.decompose S.obj.deg a' 1).2, ?_⟩
  refine Eq.trans ?_ (CommDGAlgCat.map_decompose ((constIncl S).app (op ⦋0⦌)) a' 1).symm
  exact (DirectSum.decompose_of_mem_same _ (ha' ▸ (ρ 0).map_mem hα) |>.trans ha').symm

end DerivedGeometry

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {X Y : SemifreePair k}

/-- The map of algebras of an edge of maps, on constants, is at a vertex where it is a map of
pairs the map of algebras of that map. -/
theorem map_algHom_edge {f : X ⟶ Y} {i : Fin 2}
    (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (h : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ i e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f))
    (r : X.alg.1.obj.carrier) :
    ((tensorForms Y.alg.1).map (SimplexCategory.δ i).op).hom.toAlgHom
        ((e.1.app (op ⦋1⦌) (𝟙 _)).algHom.hom.toAlgHom
          (((constIncl X.alg.1).app (op ⦋1⦌)).hom.toAlgHom r)) =
      ((constIncl Y.alg.1).app (op ⦋0⦌)).hom.toAlgHom ((algMap f).hom.toAlgHom r) := by
  let θ : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ i).op
  have hsq := congrArg ModuleTuple.Hom.algHom (e.1.naturality θ (𝟙 (op ⦋1⦌)))
  change (tensorForms X.alg.1).map θ ≫ (e.1.app (op ⦋0⦌) (𝟙 _ ≫ θ)).algHom =
    (e.1.app (op ⦋1⦌) (𝟙 _)).algHom ≫ (tensorForms Y.alg.1).map θ at hsq
  have hθ : ((SimplicialCategory.sHom X.tuple.forms Y.tuple.forms).map θ e.1).app (op ⦋0⦌) (𝟙 _) =
      e.1.app (op ⦋0⦌) (𝟙 _ ≫ θ) :=
    congrArg (e.1.app (op ⦋0⦌)) ((Category.comp_id θ).trans (Category.id_comp θ).symm)
  rw [← hθ, app_eq_tupleExtension e h, tupleExtension_algHom] at hsq
  have hr := congrArg (fun g : (tensorForms X.alg.1).obj (op ⦋1⦌) ⟶
    (tensorForms Y.alg.1).obj (op ⦋0⦌) => g.hom.toAlgHom
      (((constIncl X.alg.1).app (op ⦋1⦌)).hom.toAlgHom r)) hsq
  refine hr.symm.trans ?_
  refine (congrArg (formsMap (algMap f) (op ⦋0⦌)).hom.toAlgHom
    (X.tuple.constIncl_map θ r)).trans ?_
  exact congrArg (fun g : X.alg.1 ⟶ (tensorForms Y.alg.1).obj (op ⦋0⦌) => g.hom.toAlgHom r)
    (constIncl_formsMap (algMap f) (op ⦋0⦌))

variable [Algebra ℚ k]

/-- **Connecting elements are invariant under edges of maps**: if the algebra of the target has
no homology in degree one, the connecting elements along the two ends of an edge of maps differ
by a boundary, whatever the primitives of the images of the scalar. -/
theorem connecting_sub_mem_boundaries_of_edge {f f' : X ⟶ Y}
    (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (h₁ : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 1 e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f))
    (h₀ : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 0 e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f'))
    (hY : ∀ b ∈ Y.alg.1.obj.deg 1, Y.alg.1.obj.d b = 0 →
      ∃ c ∈ Y.alg.1.obj.deg 2, Y.alg.1.obj.d c = b)
    {g : X.alg.1.obj.carrier} (hg : g ∈ CommDGAlgCat.zeroCycles X.alg.1)
    {m w : X.module.toDGModule.carrier} (hm : m ∈ X.module.toDGModule.cycles 0)
    (hw : w ∈ X.module.toDGModule.deg 1) (hdw : X.module.toDGModule.d w = g • m)
    {a a' : Y.alg.1.obj.carrier} (ha : a ∈ Y.alg.1.obj.deg 1)
    (hda : Y.alg.1.obj.d a = (algMap f).hom.toAlgHom g) (ha' : a' ∈ Y.alg.1.obj.deg 1)
    (hda' : Y.alg.1.obj.d a' = (algMap f').hom.toAlgHom g) :
    (DGModuleOver.Hom.apply f' w - a' • DGModuleOver.Hom.apply f' m) -
        (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m) ∈
      Y.module.toDGModule.boundaries 1 := by
  classical
  let c₀ : Y.alg.1.obj ⟶ ((tensorForms Y.alg.1).obj (op ⦋0⦌)).obj :=
    ((constIncl Y.alg.1).app (op ⦋0⦌)).hom
  let cX : X.alg.1.obj ⟶ ((tensorForms X.alg.1).obj (op ⦋1⦌)).obj :=
    ((constIncl X.alg.1).app (op ⦋1⦌)).hom
  let L : DGModule ((tensorForms Y.alg.1).obj (op ⦋1⦌)).obj :=
    (Y.tuple.level (op ⦋1⦌)).obj (0 : Fin 1)
  let δ' : Fin 2 → (op ⦋1⦌ ⟶ op ⦋0⦌) := fun i => (SimplexCategory.δ i).op
  let ρ (i : Fin 2) : ((tensorForms Y.alg.1).obj (op ⦋1⦌)).obj ⟶
      ((tensorForms Y.alg.1).obj (op ⦋0⦌)).obj := ((tensorForms Y.alg.1).map (δ' i)).hom
  let G := e.1.app (op ⦋1⦌) (𝟙 _)
  have hfib := fibre_app_edge e h₁
  -- the values of the edge on constants, and at the two ends
  let u (n : ℤ) (x : X.module.toDGModule.deg n) : L.deg n :=
    ModuleTuple.onDegree G hfib n ⟨X.module.toBaseChange cX x.1, X.module.toBaseChange_mem cX x.2⟩
  have hu : ∀ (i : Fin 2) (q : X ⟶ Y),
      (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ i e =
        homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map q) →
      ∀ n (x : X.module.toDGModule.deg n), Y.tuple.restrict (δ' i) (0 : Fin 1) (u n x).1 =
        Y.module.toBaseChange c₀ (DGModuleOver.Hom.apply q x.1) := fun i q h n x => by
    have hx : (X.tuple.degreePart (0 : Fin 1) n).σ 0 (X.tuple.constantAt (0 : Fin 1) n x) =
        ⟨X.module.toBaseChange cX x.1, X.module.toBaseChange_mem cX x.2⟩ :=
      Subtype.ext (X.tuple.restrict_toBaseChange (0 : Fin 1) (SimplexCategory.σ (0 : Fin 1)).op x.1)
    have h' := congrArg Subtype.val (δ_onDegree_edge e h hfib x.2)
    rw [hx] at h'
    exact h'
  -- the scalar and a primitive of it
  let γ : ((tensorForms Y.alg.1).obj (op ⦋1⦌)).obj.carrier := G.algHom.hom.toAlgHom (cX.toAlgHom g)
  have hγ : γ ∈ ((tensorForms Y.alg.1).obj (op ⦋1⦌)).obj.deg 0 :=
    G.algHom.hom.map_mem (cX.map_mem hg.1)
  have hdγ : ((tensorForms Y.alg.1).obj (op ⦋1⦌)).obj.d γ = 0 := by
    refine (G.algHom.hom.map_d _).symm.trans
      ((congrArg G.algHom.hom.toAlgHom ?_).trans (map_zero G.algHom.hom.toAlgHom))
    exact (cX.map_d g).symm.trans ((congrArg cX.toAlgHom hg.2).trans (map_zero cX.toAlgHom))
  obtain ⟨α, hα, hdα, hα₁, a'', ha'', hca''⟩ := exists_interval_primitive Y.alg.1 hγ hdγ ha
    (by rw [hda]; exact map_algHom_edge e h₁ g)
  have hbij : Function.Bijective c₀.toAlgHom := DGModule.constIncl_zero_bijective (R := Y.alg.1)
  have hda'' : Y.alg.1.obj.d a'' = (algMap f').hom.toAlgHom g := hbij.1 (by
    refine (c₀.map_d a'').trans
      ((congrArg ((tensorForms Y.alg.1).obj (op ⦋0⦌)).obj.d hca''.symm).trans ?_)
    refine ((ρ 0).map_d α).symm.trans ((congrArg (ρ 0).toAlgHom hdα).trans ?_)
    exact map_algHom_edge e h₀ g)
  -- the cycle joining the two
  let W := u 1 ⟨w, hw⟩
  let M₀ := u 0 ⟨m, hm.1⟩
  have hdM : L.d M₀.1 = 0 := ModuleTuple.d_onDegree_eq_zero G hfib _ (by
    exact (X.module.toBaseChange_d cX m).symm.trans
      ((congrArg (X.module.toBaseChange cX) hm.2).trans (map_zero _)))
  have hdW : L.d W.1 = γ • M₀.1 := by
    refine ModuleTuple.d_onDegree_eq_smul G hfib (cX.map_mem hg.1)
      ⟨X.module.toBaseChange cX w, X.module.toBaseChange_mem cX hw⟩
      ⟨X.module.toBaseChange cX m, X.module.toBaseChange_mem cX hm.1⟩ ?_
    exact (X.module.toBaseChange_d cX w).symm.trans
      ((congrArg (X.module.toBaseChange cX) hdw).trans (X.module.toBaseChange_smul cX g m))
  have hαM : α • M₀.1 ∈ L.deg 1 := by simpa using L.smul_mem hα M₀.2
  let Z : (Y.tuple.degreePart (0 : Fin 1) 1) _⦋1⦌ := ⟨W.1 - α • M₀.1, sub_mem W.2 hαM⟩
  have hZ : L.d Z.1 = 0 := by
    show L.d (W.1 - α • M₀.1) = 0
    rw [map_sub, hdW, L.d_smul _ hα, hdM, smul_zero, smul_zero, add_zero]
    exact sub_eq_zero.2 (congrArg (· • M₀.1) hdα.symm)
  -- its values at the ends
  have hend : ∀ (i : Fin 2) (q : X ⟶ Y) (b : Y.alg.1.obj.carrier),
      (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ i e =
        homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map q) →
      (ρ i).toAlgHom α = c₀.toAlgHom b →
      Y.tuple.restrict (δ' i) (0 : Fin 1) Z.1 = Y.module.toBaseChange c₀
        (DGModuleOver.Hom.apply q w - b • DGModuleOver.Hom.apply q m) := fun i q b h hb => by
    refine (map_sub (Y.tuple.restrict (δ' i) (0 : Fin 1)) W.1 _).trans ?_
    refine Eq.trans ?_ (map_sub (Y.module.toBaseChange c₀) _ _).symm
    refine congrArg₂ (· - ·) (hu i q h 1 ⟨w, hw⟩) ?_
    refine (Y.tuple.restrict_smul (δ' i) (0 : Fin 1) α M₀.1).trans ?_
    refine Eq.trans ?_ (Y.module.toBaseChange_smul c₀ b _).symm
    exact congrArg₂ (· • ·) hb (hu i q h 0 ⟨m, hm.1⟩)
  have hmem : ∀ (q : X ⟶ Y) {b : Y.alg.1.obj.carrier}, b ∈ Y.alg.1.obj.deg 1 →
      DGModuleOver.Hom.apply q w - b • DGModuleOver.Hom.apply q m ∈
        Y.module.toDGModule.deg 1 := fun q b hb =>
    sub_mem (DGModuleOver.Hom.apply_mem q hw)
      (by simpa using Y.module.toDGModule.smul_mem hb (DGModuleOver.Hom.apply_mem q hm.1))
  have hcyc : Y.module.toDGModule.d
      (DGModuleOver.Hom.apply f w - a • DGModuleOver.Hom.apply f m) = 0 := by
    rw [map_sub, ← DGModuleOver.Hom.apply_d f w, hdw, DGModuleOver.Hom.apply_smul,
      Y.module.toDGModule.d_smul _ ha, hda, ← DGModuleOver.Hom.apply_d f m, hm.2,
      show DGModuleOver.Hom.apply f 0 = 0 from map_zero f.map.toLinearMap, smul_zero, smul_zero,
      add_zero]
    exact sub_self _
  have hsub := Y.tuple.sub_mem_boundaries_of_faces (0 : Fin 1) Z hZ (x := ⟨_, hmem f ha⟩)
    (y := ⟨_, hmem f' ha''⟩) hcyc (Subtype.ext (hend 1 f a h₁ hα₁))
    (Subtype.ext (hend 0 f' a'' h₀ hca''))
  -- the primitive at the other end does not matter
  obtain ⟨p, hp, hdp⟩ := hY (a'' - a') (sub_mem ha'' ha') (by
    rw [map_sub, hda'', hda', sub_self])
  have hp' : (a'' - a') • DGModuleOver.Hom.apply f' m ∈ Y.module.toDGModule.boundaries 1 := by
    refine ⟨p • DGModuleOver.Hom.apply f' m, ?_, ?_⟩
    · simpa using Y.module.toDGModule.smul_mem hp (DGModuleOver.Hom.apply_mem f' hm.1)
    · rw [Y.module.toDGModule.d_smul _ hp, hdp, ← DGModuleOver.Hom.apply_d f' m, hm.2,
        show DGModuleOver.Hom.apply f' 0 = 0 from map_zero f'.map.toLinearMap, smul_zero,
        smul_zero, add_zero]
  have key : ∀ u v v' t : Y.module.toDGModule.carrier, u - v' - t = u - v - t + (v - v') :=
    fun u v v' t => by abel
  rw [key _ (a'' • DGModuleOver.Hom.apply f' m), ← sub_smul]
  exact add_mem hsub hp'

end DerivedGeometry.SemifreePair
