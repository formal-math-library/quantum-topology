/-
Simplices of the underlying ∞-category of an operadic nerve in dimensions two and three.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SimplexData
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Canon.Lemmas.InfinityCat.OperadicNerveCube.Tetrahedron
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.PrOperad.Reading.Cells

/-!
# Triangles of morphisms and paths in the underlying ∞-category

Two morphisms of the topological category and a path to their composite give a triangle of the
underlying ∞-category of the operadic nerve, every triangle is one, and four of them are the
faces of a 3-simplex when their paths are compatible.

* `mem_underlying_of_faces`: membership from the faces.
* `underTriangle`, `exists_eq_underTriangle`, `exists_underTetrahedron`; `underTriangle_id_right`.
* `LinearData.tri_simplexData_underTriangle`: the value of coherent functors at a triangle.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve PrTensor PrTensor.PrOp.Fam

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A simplex all of whose faces lie over the one-point set lies over it. -/
theorem mem_underlying_of_faces {n : ℕ} (s : (OperadicNerve U hC) _⦋n + 2⦌)
    (h : ∀ l, (OperadicNerve U hC).δ l s ∈ (underlying (proj U hC)).obj (op ⦋n + 1⦌)) :
    s ∈ (underlying (proj U hC)).obj (op ⦋n + 2⦌) := by
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
  let G : ComposableArrows FinPtd.{w + 2} (n + 2) := (proj U hC).app (op ⦋n + 2⦌) s
  have hface : ∀ l : Fin (n + 3),
      (NFin.{w + 2}).δ l G = (CategoryTheory.Functor.const _).obj (FinPtd.of 1) := fun l => by
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h l)
    obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
    exact (SSet.δ_naturality_apply (proj U hC) l s).symm.trans hf.symm
  refine (nFin_eq_const G (fun i => ?_) fun {i j} f x => ?_).symm
  · obtain ⟨l, hl⟩ := exists_ne i
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hl.symm
    exact congrArg (fun H : ComposableArrows FinPtd.{w + 2} (n + 1) => (H.obj i').card) (hface l)
  · obtain ⟨l, hl⟩ : ∃ l : Fin (n + 3), l ∉ ({i, j} : Finset (Fin (n + 3))) := by
      by_contra h'
      have := (Finset.card_le_card fun l _ => not_not.1 fun hl => h' ⟨l, hl⟩ :
        (Finset.univ : Finset (Fin (n + 3))).card ≤ ({i, j} : Finset (Fin (n + 3))).card).trans
          Finset.card_le_two
      simp at this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hl.1)
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hl.2)
    exact map_ne_none_of_eq_const (G := (NFin.{w + 2}).δ l G) (hface l) (i := i') (j := j')
      (homOfLE ((Fin.succAbove_le_succAbove_iff (p := l)).1 (leOfHom f))) x

variable (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- The morphisms of one-member families depend continuously on their component. -/
theorem continuous_single_map (N M : C) :
    Continuous fun f : N ⟶ M => (Fam.single (U := U) (hC := hC) hinj).map f :=
  Fam.Hom.continuous_ofCopies (m := 1) (n := 1) id (fun f _ => f) (fun f _ => hinj f)
    (fun _ i i' h _ => absurd (Subsingleton.elim i i') h) fun _ => continuous_id

/-- A path of morphisms as a path of morphisms of one-member families. -/
def singlePath {N M : C} {f g : N ⟶ M} (γ : Path f g) :
    Path ((Fam.single (U := U) (hC := hC) hinj).map f) ((Fam.single hinj).map g) :=
  γ.map (continuous_single_map hinj N M)

variable {N₀ N₁ N₂ : C}

theorem mem_ofNerveUnderlying (f : N₀ ⟶ N₁) :
    edge ((Fam.single (U := U) (hC := hC) hinj).map f) ∈ (underlying (proj U hC)).obj (op ⦋1⦌) :=
  Set.mem_of_eq_of_mem (ofNerveUnderlying_app_mk₁ (U := U) (hC := hC) hinj f).symm
    ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).2

/-- The triangle of two morphisms and a path to their composite. -/
def underTriangle (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂) {h : N₀ ⟶ N₂} (γ : Path h (f ≫ g)) :
    (underlying (proj U hC) : SSet.{w + 2}) _⦋2⦌ :=
  ⟨OperadicNerve.triangle ((Fam.single hinj).map f) ((Fam.single hinj).map g)
      (h := (Fam.single hinj).map h) (singlePath hinj γ),
    mem_underlying_of_faces _ fun l => by
      fin_cases l
      · exact Set.mem_of_eq_of_mem (δ_zero_triangle _ _ _) (mem_ofNerveUnderlying hinj g)
      · exact Set.mem_of_eq_of_mem (δ_one_triangle _ _ _) (mem_ofNerveUnderlying hinj h)
      · exact Set.mem_of_eq_of_mem (δ_two_triangle _ _ _) (mem_ofNerveUnderlying hinj f)⟩

variable (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂) {h : N₀ ⟶ N₂} (γ : Path h (f ≫ g))

theorem δ_two_underTriangle :
    (underlying (proj U hC) : SSet.{w + 2}).δ 2 (underTriangle hinj f g γ) =
      (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  Subtype.ext ((δ_two_triangle _ _ _).trans (ofNerveUnderlying_app_mk₁ hinj f).symm)

theorem δ_zero_underTriangle :
    (underlying (proj U hC) : SSet.{w + 2}).δ 0 (underTriangle hinj f g γ) =
      (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
  Subtype.ext ((δ_zero_triangle _ _ _).trans (ofNerveUnderlying_app_mk₁ hinj g).symm)

theorem δ_one_underTriangle :
    (underlying (proj U hC) : SSet.{w + 2}).δ 1 (underTriangle hinj f g γ) =
      (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ h) :=
  Subtype.ext ((δ_one_triangle _ _ _).trans (ofNerveUnderlying_app_mk₁ hinj h).symm)

/-- The triangle of a constant path with second morphism an identity is degenerate. -/
theorem underTriangle_id_right {h : N₀ ⟶ N₁} (γ : Path h (f ≫ 𝟙 N₁))
    (hγ : ∀ t, γ t = f ≫ 𝟙 N₁) :
    underTriangle (U := U) (hC := hC) hinj f (𝟙 N₁) γ =
      (underlying (proj U hC) : SSet.{w + 2}).σ 1
        ((ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  Subtype.ext ((triangle_id_right ((Fam.single hinj).map f)
    ((Fam.single hinj).map_id N₁) (singlePath hinj γ)
    fun t => congrArg (Fam.single hinj).map (hγ t)).trans
      (congrArg ((OperadicNerve U hC).σ 1) (ofNerveUnderlying_app_mk₁ hinj f).symm))

/-! ### Every triangle is one -/

omit hinj in
/-- A morphism of one-member families that discards nothing is that of its component. -/
theorem single_map_component (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
    {N M : C} (F : Fam.singleObj U hC N ⟶ Fam.singleObj U hC M) (hF : IsKept F) :
    (Fam.single hinj).map (component (X := Fam.singleObj U hC N) (Y := Fam.singleObj U hC M)
      rfl rfl F hF) = F := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = onePos (X := Fam.singleObj U hC N) rfl := Subsingleton.elim (α := Fin 1) _ _
  exact (apply_onePos (X := Fam.singleObj U hC N) (Y := Fam.singleObj U hC M) rfl rfl F hF).symm

theorem component_single_map {N M : C} (f : N ⟶ M) (hf : IsKept ((Fam.single hinj).map f)) :
    component (X := Fam.singleObj U hC N) (Y := Fam.singleObj U hC M) rfl rfl
      ((Fam.single hinj).map f) hf = f :=
  eq_component _ _ _ _ rfl

theorem isKept_single_map {N M : C} (f : N ⟶ M) :
    IsKept ((Fam.single (U := U) (hC := hC) hinj).map f) :=
  fun _ => Option.some_ne_none _

omit hinj in
theorem exists_eq_singleObj_of_card {X : Fam U hC} (h : X.1 = 1) : ∃ N, X = Fam.singleObj U hC N := by
  obtain ⟨n, φ⟩ := X
  obtain rfl : n = 1 := h
  exact ⟨φ 0, congrArg (Sigma.mk 1) (funext fun i => congrArg φ (Subsingleton.elim i 0))⟩

/-- A triangle of one-member families that discards nothing is that of morphisms and a path. -/
theorem exists_triangle_eq_single {X Y Z : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) (hZ : Z.1 = 1)
    {F : X ⟶ Y} (hF : IsKept F) {G : Y ⟶ Z} (hG : IsKept G) {H : X ⟶ Z} (δ : Path H (F ≫ G)) :
    ∃ (N₀ N₁ N₂ : C) (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂) (h : N₀ ⟶ N₂) (γ : Path h (f ≫ g)),
      OperadicNerve.triangle F G δ = OperadicNerve.triangle ((Fam.single hinj).map f)
        ((Fam.single hinj).map g) (h := (Fam.single hinj).map h) (singlePath hinj γ) := by
  obtain ⟨N₀, rfl⟩ := exists_eq_singleObj_of_card hX
  obtain ⟨N₁, rfl⟩ := exists_eq_singleObj_of_card hY
  obtain ⟨N₂, rfl⟩ := exists_eq_singleObj_of_card hZ
  obtain ⟨f, rfl⟩ : ∃ f, (Fam.single hinj).map f = F := ⟨_, single_map_component hinj F hF⟩
  obtain ⟨g, rfl⟩ : ∃ g, (Fam.single hinj).map g = G := ⟨_, single_map_component hinj G hG⟩
  have hH : IsKept H := by
    have := IsKept.of_connected δ.continuous (t₀ := 1)
      (by rw [δ.target]; exact isKept_comp hF hG) 0
    rwa [δ.source] at this
  obtain ⟨h, rfl⟩ : ∃ h, (Fam.single hinj).map h = H := ⟨_, single_map_component hinj H hH⟩
  let γ : Path h (f ≫ g) := (componentPath (X := Fam.singleObj U hC N₀)
    (Y := Fam.singleObj U hC N₂) rfl rfl hH (isKept_comp hF hG) δ).cast
      (component_single_map hinj h hH).symm
      (component_single_map hinj (f ≫ g) (isKept_comp hF hG)).symm
  exact ⟨N₀, N₁, N₂, f, g, h, γ, congrArg (OperadicNerve.triangle _ _)
    (Path.ext (funext fun t =>
      (single_map_component hinj _ (isKept_path hH δ t)).symm))⟩

omit hinj in
/-- Every edge of a space of morphisms is that of a path. -/
theorem exists_eq_pathEdge {X Y : Fam U hC} (e : (SimplicialCategory.sHom X Y) _⦋1⦌) {m : X ⟶ Y}
    (he : (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y m) :
    ∃ (h : X ⟶ Y) (γ : Path h m), e = Fam.pathEdge γ := by
  rw [Fam.homEquiv'_eq] at he
  let E : SSet.Edge
      (TopCat.toSSetObj₀Equiv (X := TopCat.of (X ⟶ Y)).symm
        (TopCat.toSSetObj₀Equiv (X := TopCat.of (X ⟶ Y)) ((SimplicialCategory.sHom X Y).δ 1 e)))
      (TopCat.toSSetObj₀Equiv (X := TopCat.of (X ⟶ Y)).symm m) :=
    SSet.Edge.mk e (Equiv.symm_apply_apply _ _).symm he
  refine ⟨_, TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv E), ?_⟩
  change e = (TopCat.toSSetObjEdgeEquiv.symm
    (TopCat.pathEquiv.symm (TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv E)))).edge
  exact (congrArg (fun p => (TopCat.toSSetObjEdgeEquiv.symm p).edge)
    (TopCat.pathEquiv.symm_apply_apply _)).trans
      (congrArg SSet.Edge.edge (TopCat.toSSetObjEdgeEquiv.symm_apply_apply E)) |>.symm

/-- Every triangle of the underlying ∞-category is that of morphisms and a path. -/
theorem exists_eq_underTriangle (θ : (underlying (proj U hC) : SSet.{w + 2}) _⦋2⦌) :
    ∃ (N₀ N₁ N₂ : C) (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂) (h : N₀ ⟶ N₂) (γ : Path h (f ≫ g)),
      θ = underTriangle hinj f g γ := by
  have hS := isUnarySimplex_simplexFunctor θ
  obtain ⟨H, δ, hδ⟩ := exists_eq_pathEdge (CoherentNerve.twoCell (simplexFunctor θ))
    (CoherentNerve.δ_zero_twoCell (simplexFunctor θ))
  obtain ⟨N₀, N₁, N₂, f, g, h, γ, e⟩ := exists_triangle_eq_single hinj (hS.card _) (hS.card _)
    (hS.card _) (F := CoherentNerve.edge₀₁ (simplexFunctor θ)) (hS.isKept _)
    (G := CoherentNerve.edge₁₂ (simplexFunctor θ)) (hS.isKept _) δ
  refine ⟨N₀, N₁, N₂, f, g, h, γ, Subtype.ext ?_⟩
  refine ((CoherentNerve.eq_triangle (simplexFunctor θ)).trans ?_).trans e
  unfold OperadicNerve.triangle
  congr 1

/-! ### Tetrahedra -/

/-- Four triangles with compatible paths are the faces of a 3-simplex. -/
theorem exists_underTetrahedron {A B D E : C} {a : A ⟶ B} {b : B ⟶ D} {e : D ⟶ E} {c : A ⟶ D}
    {g : B ⟶ E} {l : A ⟶ E} (α : Path c (a ≫ b)) (β : Path g (b ≫ e)) (γ : Path l (a ≫ g))
    (δ : Path l (c ≫ e))
    (hh : (γ.trans (β.map (f := fun q => a ≫ q)
        ((hC A B E).comp (continuous_const.prodMk continuous_id)))).Homotopic
      ((δ.trans (α.map (f := fun q => q ≫ e)
        ((hC A D E).comp (continuous_id.prodMk continuous_const)))).cast rfl
          (Category.assoc a b e).symm)) :
    ∃ s : (underlying (proj U hC) : SSet.{w + 2}) _⦋3⦌,
      (underlying (proj U hC) : SSet.{w + 2}).δ 3 s = underTriangle hinj a b α ∧
      (underlying (proj U hC) : SSet.{w + 2}).δ 0 s = underTriangle hinj b e β ∧
      (underlying (proj U hC) : SSet.{w + 2}).δ 2 s = underTriangle hinj a g γ ∧
      (underlying (proj U hC) : SSet.{w + 2}).δ 1 s = underTriangle hinj c e δ := by
  have key := hh.map ⟨_, continuous_single_map (U := U) (hC := hC) hinj A E⟩
  obtain ⟨s, h₃, h₀, h₂, h₁⟩ := exists_tetrahedron
    (f₀₁ := (Fam.single (U := U) (hC := hC) hinj).map a) (f₁₂ := (Fam.single hinj).map b)
    (f₂₃ := (Fam.single hinj).map e) (f₀₂ := (Fam.single hinj).map c)
    (f₁₃ := (Fam.single hinj).map g) (f₀₃ := (Fam.single hinj).map l)
    (singlePath hinj α) (singlePath hinj β) (singlePath hinj γ) (singlePath hinj δ) (by
      refine ((homotopic_of_forall_eq fun t => ?_).trans key).trans
        (homotopic_of_forall_eq fun t => ?_)
      · by_cases ht : (t : ℝ) ≤ 1 / 2
        · exact ((Path.trans_apply _ _ t).trans (dif_pos ht)).trans (congrArg (Fam.single hinj).map
            ((Path.trans_apply _ _ t).trans (dif_pos ht)).symm)
        · refine ((Path.trans_apply _ _ t).trans (dif_neg ht)).trans (Eq.trans ?_
            (congrArg (Fam.single hinj).map ((Path.trans_apply _ _ t).trans (dif_neg ht)).symm))
          rfl
      · change (Fam.single hinj).map ((Path.trans δ _) t) =
          (Path.trans (y := (Fam.single hinj).map c ≫ (Fam.single hinj).map e) (singlePath hinj δ)
            (pathWhiskerRight (singlePath hinj α) ((Fam.single hinj).map e))) t
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · refine (congrArg (Fam.single hinj).map
            ((Path.trans_apply _ _ t).trans (dif_pos ht))).trans
            (Eq.trans ?_ ((Path.trans_apply _ _ t).trans (dif_pos ht)).symm)
          rfl
        · refine (congrArg (Fam.single hinj).map
            ((Path.trans_apply _ _ t).trans (dif_neg ht))).trans
            (Eq.trans ?_ ((Path.trans_apply _ _ t).trans (dif_neg ht)).symm)
          rfl)
  refine ⟨⟨s, mem_underlying_of_faces s fun l => ?_⟩, Subtype.ext h₃, Subtype.ext h₀,
    Subtype.ext h₂, Subtype.ext h₁⟩
  fin_cases l
  · exact h₀.symm ▸ (underTriangle hinj b e β).2
  · exact h₁.symm ▸ (underTriangle hinj c e δ).2
  · exact h₂.symm ▸ (underTriangle hinj a g γ).2
  · exact h₃.symm ▸ (underTriangle hinj a b α).2

/-! ### Values of coherent functors -/

variable {k : Type w} [CommRing k] (L : LinearData k C hC)

omit hinj in
theorem edgeOfSimplex_cast_of_eq {X Y : Fam U hC} {F G F' G' : X ⟶ Y} (P : Path F G)
    {s : (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))) _⦋1⦌} (e : s = Fam.pathEdge P)
    (h₀ : F' = singularVertex (X := TopCat.of (X ⟶ Y)) s 0)
    (h₁ : G' = singularVertex (X := TopCat.of (X ⟶ Y)) s 1) (eF : F' = F) (eG : G' = G) :
    Path.Homotopic ((edgeOfSimplex (X := TopCat.of (X ⟶ Y)) s 0 1).cast h₀ h₁) (P.cast eF eG) := by
  subst e eF eG
  exact edgeOfSimplex_pathEquiv (X := TopCat.of (X ⟶ Y)) P h₀ h₁

/-- The value of coherent functors at a triangle of morphisms and a path. -/
theorem LinearData.tri_simplexData_underTriangle :
    (L.simplexData (underTriangle hinj f g γ)).tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      ⟨single (L.value N₀), single (L.value N₁), single (L.value N₂),
        Hom.ofFunctor (L.fn f) (L.good f), Hom.ofFunctor (L.fn g) (L.good g),
        Hom.ofFunctor (L.fn h) (L.good h),
        compCell (L.good h) (L.good f) (L.good g)
          (L.triangleIso (Path.Homotopic.Quotient.mk γ))⟩ := by
  let F := (Fam.single (U := U) (hC := hC) hinj).map f
  let G := (Fam.single (U := U) (hC := hC) hinj).map g
  let P : Path ((Fam.single hinj).map h) (F ≫ G) := singlePath hinj γ
  let S := simplexFunctor (underTriangle (U := U) (hC := hC) hinj f g γ)
  have hS := isUnarySimplex_simplexFunctor (underTriangle (U := U) (hC := hC) hinj f g γ)
  have h01 : pointHom S (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1)) = F :=
    CoherentNerve.underlying_triangleFunctor_map_of_not (CoherentNerve.triangleChain F G)
      (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) (Fam.pathEdge P) CoherentNerve.up_zero_lt_one.{w + 1}
      CoherentNerve.up_one_lt_two.{w + 1} CoherentNerve.up_le_zero_or_eq_one_or_two_le.{w + 1}
      (Fam.δ_zero_pathEdge P) (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1)) _
  have h12 : pointHom S (CoherentNerve.edgePath ⟨1⟩ ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2)) = G :=
    CoherentNerve.underlying_triangleFunctor_map_of_not (CoherentNerve.triangleChain F G)
      (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) (Fam.pathEdge P) CoherentNerve.up_zero_lt_one.{w + 1}
      CoherentNerve.up_one_lt_two.{w + 1} CoherentNerve.up_le_zero_or_eq_one_or_two_le.{w + 1}
      (Fam.δ_zero_pathEdge P) (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _
  have h02 : pointHom S (CoherentNerve.edgePath ⟨0⟩ ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2)) =
      (Fam.single hinj).map h := by
    refine (CoherentNerve.underlying_triangleFunctor_map_of_not_mem
      (CoherentNerve.triangleChain F G)
      (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) (Fam.pathEdge P) CoherentNerve.up_zero_lt_one.{w + 1}
      CoherentNerve.up_one_lt_two.{w + 1} CoherentNerve.up_le_zero_or_eq_one_or_two_le.{w + 1}
      (Fam.δ_zero_pathEdge P) ⟨le_rfl, le_rfl⟩ _ CoherentNerve.one_not_mem_shortPath).trans ?_
    exact ((congrArg (fun q => q ≫ _) ((CoherentNerve.triangleChain F G).map_id _)).trans
      (Category.id_comp _)).trans (((congrArg (fun q => _ ≫ q)
        ((CoherentNerve.triangleChain F G).map_id _)).trans (Category.comp_id _)).trans
          ((Equiv.symm_apply_eq _).2 (Fam.δ_one_pathEdge P)))
  have hs : pointHom S CoherentNerve.longPath.{w + 1} = F ≫ G :=
    (pointHom_comp S _ _).trans (congrArg₂ (· ≫ ·) h01 h12)
  have e01 : hS.edgeComponent (by decide : (0 : Fin 3) ≤ 1) = f :=
    (component_congr _ _ h01 _ (isKept_single_map hinj f)).trans (component_single_map hinj f (isKept_single_map hinj f))
  have e12 : hS.edgeComponent (by decide : (1 : Fin 3) ≤ 2) = g :=
    (component_congr _ _ h12 _ (isKept_single_map hinj g)).trans (component_single_map hinj g (isKept_single_map hinj g))
  have e02 : hS.edgeComponent (by decide : (0 : Fin 3) ≤ 2) = h :=
    (component_congr _ _ h02 _ (isKept_single_map hinj h)).trans (component_single_map hinj h (isKept_single_map hinj h))
  refine L.tri_compCell_congr e01 e12 e02 ?_
  have hv : pathSimplex S (OrderData.pathHom (OrderData.edgePath_subset_comp
      (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (by decide : (0 : Fin 3) ≤ 1))
      (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (by decide : (1 : Fin 3) ≤ 2)))) =
        Fam.pathEdge P := by
    refine Eq.trans (congrArg (pathSimplex S)
      (OrderData.subsingleton_pathHom _ CoherentNerve.shortToLong.{w + 1})) ?_
    exact CoherentNerve.twoCell_triangle F G (Fam.pathEdge P) (Fam.δ_zero_pathEdge P)
  have hc : thickClass S (OrderData.pathHom (OrderData.edgePath_subset_comp
      (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (by decide : (0 : Fin 3) ≤ 1))
      (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (by decide : (1 : Fin 3) ≤ 2)))) =
        Path.Homotopic.Quotient.mk (P.cast h02 hs) :=
    Path.Homotopic.Quotient.eq.2 (edgeOfSimplex_cast_of_eq P hv _ _ h02 hs)
  rw [IsUnarySimplex.triangleClass, IsUnarySimplex.pathComponentClass, hc]
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  exact component_single_map hinj (γ t) (isKept_single_map hinj (γ t))

end FactorizationHomology.Bridge

end
