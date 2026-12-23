import Canon.AlgebraicTopology.Quasicategory.RightFibration
import Canon.AlgebraicTopology.Quasicategory.RightFibration.Sanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet SSet.RightFibrationSanity

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.RightFibration

/-- The vertex `1` of `Δ¹` lies in `Λ[1, 1]`. -/
lemma v_one_mem_horn : (v.{u} 1 : (Δ[1] : SSet.{u}) _⦋0⦌) ∈ (horn.{u} 1 1).obj _ :=
  (mem_horn_iff_notMem_range _ 1).2 ⟨0, by decide, fun ⟨z, hz⟩ => by
    have : (1 : Fin 2) = 0 := hz
    exact absurd this (by decide)⟩

/-- The only vertex of `Λ[1, 1]` is `1`. -/
lemma horn_one_one_vertex (x : (Λ[1, 1] : SSet.{u}) _⦋0⦌) : x.1 = v 1 := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  obtain ⟨k, hk, hr⟩ := (mem_horn_iff_notMem_range _ 1).1 hy
  fin_cases j
  · exfalso
    fin_cases k
    · exact hr ⟨0, rfl⟩
    · exact hk rfl
  · rfl

/-- `Λ[1, 1] ⊂ Δ¹` is the constant map at the vertex `1`. -/
lemma horn_one_one_ι :
    (Λ[1, 1].ι : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from _ ≫ const (v.{u} 1) := by
  refine hom_ext_vertex fun x => ?_
  rw [comp_const, const_app_vertex]
  exact horn_one_one_vertex x

/-- `{1} ⊂ Δ¹` lifts against every right fibration (it is `Λ[1, 1] ⊂ Δ¹`). -/
lemma hasLiftingProperty_const_one {X Y : SSet.{u}} (q : X ⟶ Y) (hq : IsRightFibration q) :
    HasLiftingProperty (const (v.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q := by
  have := hq 0 1 (by decide)
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (stdSimplex.isTerminalObj₀.from _ ≫ t) Λ[1, 1].ι q b :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, horn_one_one_ι]⟩
  let i₁ : (Δ[0] : SSet.{u}) ⟶ Λ[1, 1] := yonedaEquiv.symm ⟨v 1, v_one_mem_horn⟩
  have hi : i₁ ≫ Λ[1, 1].ι = const (v.{u} 1) := by
    rw [horn_one_one_ι, ← Category.assoc, comp_const]
  exact ⟨⟨{ l := sq'.lift
            fac_left := by
              rw [← hi, Category.assoc, sq'.fac_left, ← Category.assoc]
              conv_rhs => rw [← Category.id_comp t]
              congr 1
              exact stdSimplex.isTerminalObj₀.hom_ext _ _
            fac_right := sq'.fac_right }⟩⟩

/-- The slice `Δ¹/1 = Δ¹`, with the identity and the vertex `1`, is a contravariant fibrant
replacement of the vertex `1 : Δ⁰ → Δ¹`: `{1} ⊂ Δ¹` is right anodyne.
Standard example: the representable right fibration `h_1 = Δ¹/1 → Δ¹` (Cisinski 4.4.29).
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
noncomputable def vertexReplacement_sliceOne :
    VertexReplacement (fun _ _ p ↦ IsRightFibration p) (v.{u} 1) where
  obj := Over.mk (𝟙 Δ[1])
  fibration := isRightFibration_id _
  pt := v 1
  hom_pt := rfl
  anodyne _ _ q hq := hasLiftingProperty_const_one q hq

section MappingSpace

variable {C : SSet.{u}}

/-- The projection `Map_C(F, G) → Hom(F, G)`. -/
noncomputable def π₁ (F G : Over C) : relativeMappingSpaceOver F G ⟶ (ihom F.left).obj G.left :=
  pullback.fst ((ihom F.left).map G.hom) (curry (fst F.left (𝟙_ _) ≫ F.hom))

lemma π₁_condition (F G : Over C) : π₁ F G ≫ (ihom F.left).map G.hom =
    toUnit _ ≫ curry (fst F.left (𝟙_ _) ≫ F.hom) := by
  have h := pullback.condition (f := (ihom F.left).map G.hom)
    (g := curry (fst F.left (𝟙_ _) ≫ F.hom))
  rw [toUnit_unique (pullback.snd _ _) (toUnit _)] at h
  exact h

/-- The evaluation `F × Map_C(F, G) → G`. -/
noncomputable def ev (F G : Over C) : F.left ⊗ relativeMappingSpaceOver F G ⟶ G.left :=
  uncurry (π₁ F G)

lemma ev_hom (F G : Over C) : ev F G ≫ G.hom = fst _ _ ≫ F.hom := by
  rw [ev, ← uncurry_natural_right, π₁_condition, uncurry_natural_left, uncurry_curry]
  simp

/-- A map `F × T → G` over `C` as a map `T → Map_C(F, G)`. -/
noncomputable def mk {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : T ⟶ relativeMappingSpaceOver F G :=
  pullback.lift (curry g) (toUnit T) (by
    rw [← curry_natural_right, hg, ← curry_natural_left]
    simp)

lemma mk_π₁ {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : mk g hg ≫ π₁ F G = curry g :=
  pullback.lift_fst _ _ _

lemma whiskerLeft_mk_ev {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : (F.left ◁ mk g hg) ≫ ev F G = g := by
  rw [ev, ← uncurry_natural_left, mk_π₁, uncurry_curry]

lemma hom_ext_ev {F G : Over C} {T : SSet.{u}} {φ ψ : T ⟶ relativeMappingSpaceOver F G}
    (h : (F.left ◁ φ) ≫ ev F G = (F.left ◁ ψ) ≫ ev F G) : φ = ψ := by
  refine pullback.hom_ext (f := (ihom F.left).map G.hom)
    (g := curry (fst F.left (𝟙_ _) ≫ F.hom)) ?_ (toUnit_unique _ _)
  apply uncurry_injective
  change uncurry (φ ≫ π₁ F G) = uncurry (ψ ≫ π₁ F G)
  rw [uncurry_natural_left, uncurry_natural_left]
  exact h

lemma precomp_π₁ {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    relativeMappingSpaceOver.precomp i G ≫ π₁ F' G = π₁ F G ≫ (pre i.left).app G.left :=
  pullback.lift_fst _ _ _

lemma precomp_ev {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    (F'.left ◁ relativeMappingSpaceOver.precomp i G) ≫ ev F' G = (i.left ▷ _) ≫ ev F G := by
  rw [ev, ev, ← uncurry_natural_left, precomp_π₁, uncurry_pre_app]

end MappingSpace

/-- The constant simplicial set `K(S)` (the discrete ∞-groupoid on `S`). -/
abbrev discrete (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_SSet.yonedaEquiv {S : Type u} {m : ℕ} (g : Δ[m] ⟶ discrete S)
    (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_discrete (S : Type u) : KanComplex (discrete S) := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_SSet.yonedaEquiv, app_eq_SSet.yonedaEquiv] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : S := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := discrete S) (n := ⦋n + 1⦌)).symm x, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_SSet.yonedaEquiv (stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_SSet.yonedaEquiv, Equiv.apply_symm_apply, key]

/-- The projection `K(S) × B → B` is a right fibration (fill the `K(S)` component, a
Kan complex, and keep the `B` component). -/
theorem isRightFibration_snd (S : Type u) (B : SSet.{u}) :
    IsRightFibration (snd (discrete S) B) := by
  intro n i _
  refine ⟨fun {σ τ} sq => ?_⟩
  have := kanComplex_discrete S
  obtain ⟨ρ, hρ⟩ := KanComplex.hornFilling (σ ≫ fst _ _)
  exact ⟨⟨{ l := lift ρ τ
            fac_left := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, hρ]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- The trivial bundle `K(Bool) × Δ¹ → Δ¹` as a right fibrant object over `Δ¹`. -/
abbrev boolBundle : RightFibrantOver Δ[1] :=
  ⟨Over.mk (snd (discrete.{u} (ULift Bool)) Δ[1]), isRightFibration_snd _ _⟩

/-- The collapse `Δ¹ → Δ⁰`. -/
noncomputable abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The section of `Map_{Δ¹}((Δ¹, 1), X) → Map_{Δ¹}(h_1, X) ≃ X_1` for the trivial bundle
`X = K(Bool) × Δ¹ → Δ¹` and the edge `0 → 1`: a map `h_1 × T → X` over `Δ¹` is extended to
`Δ¹ × T → X` over `Δ¹`, constantly in the fibre `K(Bool)`.
Standard example: the trivial right fibration `K(Bool) × Δ¹ → Δ¹` over the edge `0 → 1`
(Cisinski 4.5.3).
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
noncomputable def restrictionSection_boolBundle :
    RestrictionSection boolBundle.{u} (𝟙 Δ[1]) where
  sec := mk (F := Over.mk (𝟙 Δ[1]))
    (lift ((collapse ▷ _) ≫ ev (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1])) boolBundle.obj ≫ fst _ _)
      (fst _ _)) (by simp)
  sec_comp := by
    apply hom_ext_ev
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, precomp_ev]
    simp only [Over.homMk_left, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [whisker_exchange_assoc, whiskerLeft_mk_ev]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← comp_whiskerRight_assoc,
        show stdSimplex.δ 0 ≫ collapse.{u} = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
      simp
    · rw [Category.assoc, lift_snd]
      have := ev_hom (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1])) boolBundle.{u}.obj
      simp only [Over.mk_hom, Category.comp_id] at this
      simp only [this]
      simp

section Join

open SimplexCategory

lemma simplexHom_ext {a b : SimplexCategory} {f g : a ⟶ b}
    (h : ∀ i, f.toOrderHom i = g.toOrderHom i) : f = g :=
  Hom.ext _ _ (OrderHom.ext _ _ (funext h))

/-- The map `[0] ⋆ f : [m + 1] → [n + 1]`, fixing `0`. -/
def consMap {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  mkHom ⟨fun i => Fin.cases 0 (fun j => (f.toOrderHom j).succ) i, by
    intro a b h
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ b =>
        simpa using f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩

/-- The function underlying `f ⋆ [0]`. -/
def snocFun {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 2)) : Fin (n.len + 2) :=
  Fin.lastCases (Fin.last _) (fun j => (f.toOrderHom j).castSucc) i

@[simp] lemma snocFun_last {m n : SimplexCategory} (f : m ⟶ n) :
    snocFun f (Fin.last _) = Fin.last _ := by
  simp [snocFun]

@[simp] lemma snocFun_castSucc {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    snocFun f i.castSucc = (f.toOrderHom i).castSucc := by
  simp [snocFun]

/-- The map `f ⋆ [0] : [m + 1] → [n + 1]`, fixing the last vertex. -/
def snocMap {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  mkHom ⟨snocFun f, by
    intro a b h
    induction b using Fin.lastCases with
    | last => rw [snocFun_last]; exact Fin.le_last _
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd h (by simp)
      | cast a =>
        rw [snocFun_castSucc, snocFun_castSucc, Fin.castSucc_le_castSucc_iff]
        exact f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h)⟩

lemma snocMap_apply {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 2)) :
    (snocMap f).toOrderHom i = snocFun f i := rfl

/-- `[n] ⊂ [0] ⋆ [n]`. -/
def succHom (n : SimplexCategory) : n ⟶ ⦋n.len + 1⦌ :=
  mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

/-- `[n] ⊂ [n] ⋆ [0]`. -/
def castSuccHom (n : SimplexCategory) : n ⟶ ⦋n.len + 1⦌ :=
  mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩

lemma consMap_id (n : SimplexCategory) : consMap (𝟙 n) = 𝟙 _ :=
  simplexHom_ext fun i => by induction i using Fin.cases <;> rfl

lemma consMap_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    consMap (f ≫ g) = consMap f ≫ consMap g :=
  simplexHom_ext fun i => by induction i using Fin.cases <;> rfl

lemma snocMap_id (n : SimplexCategory) : snocMap (𝟙 n) = 𝟙 _ :=
  simplexHom_ext fun i => by
    induction i using Fin.lastCases <;> simp [snocMap_apply]

lemma snocMap_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    snocMap (f ≫ g) = snocMap f ≫ snocMap g :=
  simplexHom_ext fun i => by
    induction i using Fin.lastCases <;> simp [snocMap_apply]

lemma const_consMap {m n : SimplexCategory} (f : m ⟶ n) :
    const ⦋0⦌ _ 0 ≫ consMap f = const ⦋0⦌ _ 0 :=
  simplexHom_ext fun _ => rfl

lemma const_snocMap {m n : SimplexCategory} (f : m ⟶ n) :
    const ⦋0⦌ _ (Fin.last _) ≫ snocMap f = const ⦋0⦌ _ (Fin.last _) :=
  simplexHom_ext fun _ => by simp [snocMap_apply]

lemma succHom_consMap {m n : SimplexCategory} (f : m ⟶ n) :
    succHom m ≫ consMap f = f ≫ succHom n :=
  simplexHom_ext fun _ => rfl

lemma castSuccHom_snocMap {m n : SimplexCategory} (f : m ⟶ n) :
    castSuccHom m ≫ snocMap f = f ≫ castSuccHom n :=
  simplexHom_ext fun i => by
    change snocFun f i.castSucc = (f.toOrderHom i).castSucc
    simp

end Join

/-- The coslice `x\X`: its `n`-simplices are the `(n + 1)`-simplices of `X` with first vertex
`x` (the right adjoint of `Δ⁰ ⋆ −` at `x : Δ⁰ → X`). -/
def coslice (X : SSet.{u}) (x : X _⦋0⦌) : SSet.{u} where
  obj n := {σ : X.obj (op ⦋n.unop.len + 1⦌) //
    X.map (SimplexCategory.const ⦋0⦌ _ 0).op σ = x}
  map f := ↾fun σ => ⟨X.map (consMap f.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, const_consMap]; exact σ.2⟩
  map_id n := by
    ext σ
    change X.map (consMap (𝟙 n.unop)).op σ.1 = σ.1
    rw [consMap_id, op_id, Functor.map_id_apply]
  map_comp f g := by
    ext σ
    change X.map (consMap (g.unop ≫ f.unop)).op σ.1 = _
    rw [consMap_comp, op_comp, Functor.map_comp_apply]
    rfl

/-- The slice `X/b`: its `n`-simplices are the `(n + 1)`-simplices of `X` with last vertex `b`. -/
def slice (X : SSet.{u}) (b : X _⦋0⦌) : SSet.{u} where
  obj n := {σ : X.obj (op ⦋n.unop.len + 1⦌) //
    X.map (SimplexCategory.const ⦋0⦌ _ (Fin.last _)).op σ = b}
  map f := ↾fun σ => ⟨X.map (snocMap f.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, const_snocMap]; exact σ.2⟩
  map_id n := by
    ext σ
    change X.map (snocMap (𝟙 n.unop)).op σ.1 = σ.1
    rw [snocMap_id, op_id, Functor.map_id_apply]
  map_comp f g := by
    ext σ
    change X.map (snocMap (g.unop ≫ f.unop)).op σ.1 = _
    rw [snocMap_comp, op_comp, Functor.map_comp_apply]
    rfl

/-- The projection `x\X → X` (restriction to the face opposite the cone point). -/
def coslice.π (X : SSet.{u}) (x : X _⦋0⦌) : coslice X x ⟶ X where
  app n := ↾fun σ => X.map (succHom n.unop).op σ.1
  naturality m n f := by
    ext σ
    change X.map (succHom n.unop).op (X.map (consMap f.unop).op σ.1) =
      X.map f (X.map (succHom m.unop).op σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, succHom_consMap]
    rfl

/-- The projection `X/b → X`. -/
def slice.π (X : SSet.{u}) (b : X _⦋0⦌) : slice X b ⟶ X where
  app n := ↾fun σ => X.map (castSuccHom n.unop).op σ.1
  naturality m n f := by
    ext σ
    change X.map (castSuccHom n.unop).op (X.map (snocMap f.unop).op σ.1) =
      X.map f (X.map (castSuccHom m.unop).op σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, castSuccHom_snocMap]
    rfl

/-- The map of coslices `x\X → f(x)\Y` induced by `f : X → Y`. -/
def coslice.map {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    coslice X x ⟶ coslice Y (f.app _ x) where
  app n := ↾fun σ => ⟨f.app _ σ.1, by rw [← NatTrans.naturality_apply, σ.2]⟩
  naturality m n g := by
    ext σ
    apply Subtype.ext
    exact NatTrans.naturality_apply f (consMap g.unop).op _

lemma coslice.map_π {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    coslice.map f x ≫ coslice.π Y _ = coslice.π X x ≫ f := by
  ext n σ
  exact (NatTrans.naturality_apply f _ σ.1).symm
section Comparison

variable {A B : SSet.{u}} (p : A ⟶ B) (e : Δ[1] ⟶ B)

/-- The edge `(e, b₀) → (1_{b₁}, b₁)` of `B/b₁`, `b₁ = e(1)`: the degenerate `2`-simplex `s₁ e`
(the edge `e` viewed as a map from `e` to `1_{b₁}` in `B/b₁`). -/
noncomputable def sliceEdge : (slice B (e.app _ (v 1))) _⦋1⦌ :=
  ⟨B.map (SimplexCategory.σ 1).op (yonedaEquiv e), by
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.const ⦋0⦌ _ (Fin.last _) ≫ SimplexCategory.σ 1 =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 from simplexHom_ext fun i => by fin_cases i; rfl,
      yonedaEquiv_naturality, yonedaEquiv_comp]
    rfl⟩

/-- The map `v : Δ¹ → B/b₁` of (4.4.35). -/
noncomputable def sliceEdgeMap : Δ[1] ⟶ slice B (e.app _ (v 1)) := yonedaEquiv.symm (sliceEdge e)

lemma sliceEdgeMap_π : sliceEdgeMap e ≫ slice.π B _ = e := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, sliceEdgeMap, Equiv.apply_symm_apply]
  change B.map _ (B.map _ _) = _
  rw [← Functor.map_comp_apply, ← op_comp,
    show castSuccHom ⦋1⦌ ≫ SimplexCategory.σ 1 = 𝟙 _ from
      simplexHom_ext fun i => by fin_cases i <;> rfl,
    op_id, Functor.map_id_apply]

/-- `u : A′ = Δ¹ ×_B A → A/b₁ = B/b₁ ×_B A`, induced by `v : Δ¹ → B/b₁`. -/
noncomputable def toSliceMap : pullback e p ⟶ pullback (slice.π B (e.app _ (v 1))) p :=
  pullback.map _ _ _ _ (sliceEdgeMap e) (𝟙 A) (𝟙 B) (by rw [Category.comp_id, sliceEdgeMap_π])
    (by simp)

/-- The vertex `a′ = (0, a₀)` of `A′`. -/
noncomputable def baseVertex (a₀ : A _⦋0⦌)
    (h : SSet.yonedaEquiv.symm (v 0) ≫ e = SSet.yonedaEquiv.symm a₀ ≫ p) : (pullback e p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ h)

/-- The square (4.4.35.2) for `p`, `v = e` and `a₀` over `p(a₀) = e(0)`: `A/b₁ = B/b₁ ×_B A`,
`u : A′ → A/b₁`, the coslices `a′\A′ → A′` and `u(a′)\(A/b₁) = (v, a₀)\(A/b₁) → A/b₁`, and the
map of coslices induced by `u`. -/
noncomputable def cosliceComparisonData (a₀ : A _⦋0⦌)
    (h : SSet.yonedaEquiv.symm (v 0) ≫ e = SSet.yonedaEquiv.symm a₀ ≫ p) :
    CosliceComparisonData p e where
  slice := pullback (slice.π B (e.app _ (v 1))) p
  toSlice := toSliceMap p e
  src := Over.mk (coslice.π _ (baseVertex p e a₀ h))
  tgt := Over.mk (coslice.π _ ((toSliceMap p e).app _ (baseVertex p e a₀ h)))
  map := coslice.map (toSliceMap p e) (baseVertex p e a₀ h)
  comm := coslice.map_π _ _

end Comparison

/-- `s₁ : Δ² → Δ¹` (`0 ↦ 0`, `1, 2 ↦ 1`), the nerve of a functor `[2] → [1]`. -/
noncomputable abbrev collapseTwo : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ 1)

/-- The square (4.4.35.2) of Cisinski for `p = s₁ : Δ² → Δ¹` (the nerve of the functor
`[2] → [1]`, `0 ↦ 0`, `1, 2 ↦ 1`), the edge `v = 0 → 1` of `Δ¹` and `a₀ = 0`:
`A/b₁ = Δ¹/1 ×_{Δ¹} Δ²`,
`u : A′ = Δ¹ ×_{Δ¹} Δ² → A/b₁`, the coslices `a′\A′` and `(v, a₀)\(A/b₁)` with their projections,
and the map of coslices induced by `u`.
Standard example: Cisinski 4.4.35 at the nerve of a functor, where the comparison (4.4.35.5)
is invertible.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def cosliceComparisonData_collapseTwo :
    CosliceComparisonData collapseTwo.{u} (𝟙 Δ[1]) :=
  cosliceComparisonData collapseTwo (𝟙 Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl)

end HT.Witnesses.AlgebraicTopology.Quasicategory.RightFibration
