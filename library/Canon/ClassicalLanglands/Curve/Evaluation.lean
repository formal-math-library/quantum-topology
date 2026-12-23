import Canon.ClassicalLanglands.VectorBundle

/-!
# The evaluation `E ⊗ (E^∨ ⊗ W) → W`

For sheaves of modules `E` and `W` the maps `E|_U → W|_U` form a sheaf `Hom(E, W)`. The map
`E^∨ ⊗ W → Hom(E, W)`, `φ ⊗ w ↦ (m ↦ φ(m) w)`, evaluated at sections of `E`, gives the evaluation
`E ⊗ (E^∨ ⊗ W) → W`, `m ⊗ (φ ⊗ w) ↦ φ(m) w`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.localHom M N`: the sheaf `Hom(M, N)`.
* `AlgebraicGeometry.Scheme.Modules.dualEvalTwist E W`: the evaluation.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The maps from `M` to `N` over `U`: compatible families of `Γ(X, V)`-linear maps
`Γ(M, V) → Γ(N, V)` for the opens `V ⊆ U`. -/
def localHoms (M N : X.Modules) (U : X.Opens) :
    AddSubgroup (∀ V : {V : X.Opens // V ≤ U}, Γ(M, V.1) →ₗ[Γ(X, V.1)] Γ(N, V.1)) where
  carrier := {φ | ∀ (V W : X.Opens) (hV : V ≤ U) (h : W ≤ V) (m : Γ(M, V)),
    sectionRes N h (φ ⟨V, hV⟩ m) = φ ⟨W, h.trans hV⟩ (sectionRes M h m)}
  add_mem' {φ ψ} hφ hψ V W hV h m := by simp [hφ V W hV h m, hψ V W hV h m]
  zero_mem' V W hV h m := by simp
  neg_mem' {φ} hφ V W hV h m := by simp [hφ V W hV h m]

/-- A function on `U` times a map. -/
instance localHomsSMul (M N : X.Modules) (U : X.Opens) : SMul Γ(X, U) (localHoms M N U) where
  smul r φ := ⟨fun V => resRing V.2 r • φ.1 V, fun V W hV h m => by
    simp only [LinearMap.smul_apply, sectionRes_smul, φ.2 V W hV h m, resRing_resRing]⟩

theorem localHoms_smul_apply {M N : X.Modules} {U : X.Opens} (r : Γ(X, U)) (φ : localHoms M N U)
    (V : {V : X.Opens // V ≤ U}) (m : Γ(M, V.1)) : (r • φ).1 V m = resRing V.2 r • φ.1 V m :=
  rfl

instance localHomsModule (M N : X.Modules) (U : X.Opens) :
    Module Γ(X, U) (localHoms M N U) where
  one_smul φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [localHoms_smul_apply]
  mul_smul r s φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [localHoms_smul_apply, mul_smul]
  smul_zero r := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [localHoms_smul_apply]
  smul_add r φ ψ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [localHoms_smul_apply, smul_add]
  add_smul r s φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [localHoms_smul_apply, add_smul]
  zero_smul φ := Subtype.ext <| funext fun V => LinearMap.ext fun m => by
    simp [localHoms_smul_apply]

/-- Restriction of maps to a smaller open. -/
def restrictLocalHoms {M N : X.Modules} {U U' : X.Opens} (h : U' ≤ U) :
    localHoms M N U →+ localHoms M N U' where
  toFun φ := ⟨fun V => φ.1 ⟨V.1, V.2.trans h⟩, fun V W hV hW m => φ.2 V W (hV.trans h) hW m⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of maps from `M` to `N`, as a presheaf of abelian groups. -/
def localHomsAb (M N : X.Modules) : TopCat.Presheaf Ab.{u} X where
  obj U := AddCommGrpCat.of (localHoms M N U.unop)
  map i := AddCommGrpCat.ofHom (restrictLocalHoms i.unop.le)

/-- The presheaf of maps from `M` to `N`, as a presheaf of modules. -/
def localHomsPresheaf (M N : X.Modules) : X.PresheafOfModules :=
  letI (U : (Opens X)ᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((localHomsAb M N).obj U) :=
    inferInstanceAs (Module Γ(X, U.unop) (localHoms M N U.unop))
  _root_.PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (localHomsAb M N)
    fun U U' i r φ => Subtype.ext <| funext fun V => LinearMap.ext fun m => by
      change resRing (V.2.trans i.unop.le) r • φ.1 ⟨V.1, _⟩ m =
        resRing V.2 (X.presheaf.map i r) • φ.1 ⟨V.1, _⟩ m
      congr 1
      exact ConcreteCategory.congr_hom (X.presheaf.map_comp i (homOfLE V.2).op) r

theorem isSheaf_localHomsAb (M N : X.Modules) :
    TopCat.Presheaf.IsSheaf (localHomsAb M N) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let O : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  have cover : ∀ V : X.Opens, V ≤ iSup U → V ≤ ⨆ i, V ⊓ U i := fun V hV x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hx)
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  have local_eq : ∀ (V : X.Opens), V ≤ iSup U → ∀ x y : Γ(N, V),
      (∀ i, sectionRes N (inf_le_left : V ⊓ U i ≤ V) x = sectionRes N inf_le_left y) → x = y :=
    fun V hV x y h => O.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun i => homOfLE inf_le_left)
      (cover V hV) x y h
  have hs' : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (m : Γ(M, W)),
      (s i).1 ⟨W, hi⟩ m = (s j).1 ⟨W, hj⟩ m := fun i j W hi hj m =>
    LinearMap.congr_fun (congrFun (congrArg Subtype.val (hs i j)) ⟨W, le_inf hi hj⟩) m
  have glue : ∀ (V : {V : X.Opens // V ≤ iSup U}) (m : Γ(M, V.1)), ∃ g : Γ(N, V.1),
      ∀ i, sectionRes N inf_le_left g = (s i).1 ⟨V.1 ⊓ U i, inf_le_right⟩ (sectionRes M inf_le_left
          m) := by
    intro V m
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun i => V.1 ⊓ U i) V.1
      (fun i => homOfLE inf_le_left) (cover _ V.2)
      (fun i => (s i).1 ⟨V.1 ⊓ U i, inf_le_right⟩ (sectionRes M inf_le_left m)) (by
        intro i j
        refine ((s i).2 (V.1 ⊓ U i) _ inf_le_right inf_le_left _).trans ?_
        refine Eq.trans ?_ ((s j).2 (V.1 ⊓ U j) _ inf_le_right inf_le_right _).symm
        rw [sectionRes_sectionRes, sectionRes_sectionRes]
        exact hs' i j _ _ _ _)
    exact ⟨g, hg⟩
  choose g hg using glue
  have hlin : ∀ (V : {V : X.Opens // V ≤ iSup U}), ∀ r : Γ(X, V.1), ∀ m m' : Γ(M, V.1),
      g V (r • m + m') = r • g V m + g V m' := fun V r m m' => by
    refine local_eq _ V.2 _ _ fun i => ?_
    rw [hg, map_add (sectionRes N _), sectionRes_smul N, hg, hg, map_add, sectionRes_smul,
        LinearMap.map_add,
      LinearMap.map_smul]
  have hg0 : ∀ V, g V 0 = 0 := fun V => by simpa using hlin V 1 0 0
  refine ⟨⟨fun V =>
      { toFun := g V
        map_add' := fun m m' => by simpa using hlin V 1 m m'
        map_smul' := fun r m => by simpa [hg0] using hlin V r m 0 },
      fun V W hV h m => ?_⟩, fun i => ?_, fun t ht => ?_⟩
  · refine local_eq W (h.trans hV) _ _ fun i => ?_
    change sectionRes N inf_le_left (sectionRes N h (g ⟨V, hV⟩ m)) = sectionRes N inf_le_left (g
        ⟨W, _⟩ (sectionRes M h m))
    rw [hg ⟨W, _⟩ (sectionRes M h m) i, sectionRes_sectionRes M,
      ← sectionRes_sectionRes N (inf_le_left : V ⊓ U i ≤ V) (inf_le_inf_right (U i) h) (g ⟨V, hV⟩ m)
        |>.trans (sectionRes_sectionRes N h inf_le_left _).symm, hg ⟨V, hV⟩ m i,
      (s i).2 (V ⊓ U i) (W ⊓ U i) inf_le_right (inf_le_inf_right _ h), sectionRes_sectionRes M]
  · refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    show g ⟨V.1, V.2.trans (le_iSup U i)⟩ m = (s i).1 V m
    refine local_eq V.1 (V.2.trans (le_iSup U i)) _ _ fun j => ?_
    rw [hg ⟨V.1, _⟩ m j, (s i).2 V.1 (V.1 ⊓ U j) V.2 inf_le_left m]
    exact hs' _ _ _ _ _ _
  · refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    refine local_eq V.1 V.2 _ _ fun i => ?_
    show sectionRes N inf_le_left (t.1 V m) = sectionRes N inf_le_left (g V m)
    rw [t.2 V.1 (V.1 ⊓ U i) V.2 inf_le_left m, hg V m i, ← ht i]
    rfl

/-- The sheaf `Hom(M, N)` of local maps from `M` to `N`. -/
def localHom (M N : X.Modules) : X.Modules where
  val := localHomsPresheaf M N
  isSheaf := isSheaf_localHomsAb M N

/-- The local map `m ↦ φ(m) w` given by a functional `φ` on `M` and a section `w` of `N`. -/
def functionalSMul {M N : X.Modules} {U : X.Opens} (φ : functionals M U) (w : Γ(N, U)) :
    localHoms M N U :=
  ⟨fun V => (LinearMap.toSpanSingleton Γ(X, V.1) Γ(N, V.1) (sectionRes N V.2 w)).comp (φ.1 V),
    fun V W hV h m => by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, sectionRes_smul,
          sectionRes_sectionRes,
        φ.2 V W hV h m]⟩

theorem functionalSMul_apply {M N : X.Modules} {U : X.Opens} (φ : functionals M U) (w : Γ(N, U))
    (V : {V : X.Opens // V ≤ U}) (m : Γ(M, V.1)) :
    (functionalSMul φ w).1 V m = φ.1 V m • sectionRes N V.2 w :=
  rfl

/-- The map `M^∨ ⊗ N → Hom(M, N)`, `φ ⊗ w ↦ (m ↦ φ(m) w)`. -/
def dualTensorToLocalHom (M N : X.Modules) : tensorObj (dual M) N ⟶ localHom M N :=
  tensorDesc
    (fun U => LinearMap.mk₂ Γ(X, U)
      (fun (φ : functionals M U) w =>
        (show Γ(localHom M N, U) from functionalSMul φ w))
      (fun φ φ' w => Subtype.ext <| funext fun V => LinearMap.ext fun m => add_smul _ _ _)
      (fun r φ w => Subtype.ext <| funext fun V => LinearMap.ext fun m => mul_smul _ _ _)
      (fun φ w w' => Subtype.ext <| funext fun V => LinearMap.ext fun m => by
        show φ.1 V m • sectionRes N V.2 (w + w') = φ.1 V m • sectionRes N V.2 w + φ.1 V m •
            sectionRes N V.2 w'
        rw [map_add, smul_add])
      (fun r φ w => Subtype.ext <| funext fun V => LinearMap.ext fun m => by
        show φ.1 V m • sectionRes N V.2 (r • w) = resRing V.2 r • φ.1 V m • sectionRes N V.2 w
        rw [sectionRes_smul, smul_comm]))
    fun U V h (φ : functionals M U) w => Subtype.ext <| funext fun W => LinearMap.ext fun m => by
      show φ.1 ⟨W.1, W.2.trans h⟩ m • sectionRes N (W.2.trans h) w =
        φ.1 ⟨W.1, W.2.trans h⟩ m • sectionRes N W.2 (sectionRes N h w)
      rw [sectionRes_sectionRes]

/-- The evaluation `M ⊗ Hom(M, N) → N`. -/
def localHomEval (M N : X.Modules) : tensorObj M (localHom M N) ⟶ N :=
  tensorDesc
    (fun U => LinearMap.mk₂ Γ(X, U)
      (fun m (φ : localHoms M N U) => φ.1 ⟨U, le_rfl⟩ m)
      (fun m m' φ => (φ.1 ⟨U, le_rfl⟩).map_add m m')
      (fun r m φ => (φ.1 ⟨U, le_rfl⟩).map_smul r m)
      (fun m φ ψ => rfl)
      (fun r m φ => by
        show resRing le_rfl r • φ.1 ⟨U, le_rfl⟩ m = r • φ.1 ⟨U, le_rfl⟩ m
        congr 1
        exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r))
    fun U V h m (φ : localHoms M N U) => φ.2 U V le_rfl h m

/-- The evaluation `E ⊗ (E^∨ ⊗ W) → W`, `m ⊗ (φ ⊗ w) ↦ φ(m) w`, of the dual on `E`, twisted by
`W`.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (dual of a sheaf of modules; Stacks Project, Tag 01CM) -/
def dualEvalTwist (E W : X.Modules) : tensorObj E (tensorObj (dual E) W) ⟶ W :=
  tensorMap (𝟙 E) (dualTensorToLocalHom E W) ≫ localHomEval E W

end AlgebraicGeometry.Scheme.Modules

end
