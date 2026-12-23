import Canon.AlgebraicGeometry.IndCoh.ShriekFunctoriality

/-!
# The push-forward of ind-coherent sheaves along a flat schematic map

Base change on schemes, functorial for compositions, gives the push-forward along every flat
schematic map of prestacks.
-/

universe u₁ w₁ v u

open CategoryTheory Opposite Limits AlgebraicGeometry AlgebraicGeometry.IndCohData
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.Bicategory

namespace ComplementaryLemmas.SchematicPushforward

section Isomorphisms

variable {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]

/-- Naturality of `δ`, read through isomorphisms at the corners. -/
theorem map_eq_of_isos {F : C₁ ⥤ C₂} {P : C₃ ⥤ C₁} {G : C₃ ⥤ C₄} {Q : C₄ ⥤ C₂}
    (δ : P ⋙ F ≅ G ⋙ Q) {A₁ A₂ : C₁} {B₁ B₂ : C₃} {A₁' A₂' : C₂} {B₁' B₂' : C₄}
    (b₁ : A₁ ≅ P.obj B₁) (b₂ : A₂ ≅ P.obj B₂) (b₁' : A₁' ≅ Q.obj B₁') (b₂' : A₂' ≅ Q.obj B₂')
    (m₁ : A₁' ≅ F.obj A₁) (m₂ : A₂' ≅ F.obj A₂) (n₁ : B₁' ≅ G.obj B₁) (n₂ : B₂' ≅ G.obj B₂)
    (e₁ : b₁'.hom ≫ Q.map n₁.hom = m₁.hom ≫ F.map b₁.hom ≫ δ.hom.app B₁)
    (e₂ : b₂'.hom ≫ Q.map n₂.hom = m₂.hom ≫ F.map b₂.hom ≫ δ.hom.app B₂) (φ : B₁ ⟶ B₂) :
    m₁.hom ≫ F.map (b₁.hom ≫ P.map φ ≫ b₂.inv) ≫ m₂.inv =
      b₁'.hom ≫ Q.map (n₁.hom ≫ G.map φ ≫ n₂.inv) ≫ b₂'.inv := by
  have n := δ.hom.naturality φ
  rw [Functor.comp_map, Functor.comp_map] at n
  rw [← cancel_mono (b₂'.hom ≫ Q.map n₂.hom), e₂]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc, n]
  rw [← e₂, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id, reassoc_of% e₁]

variable (P : C₁ ⥤ C₂)

/-- A map conjugate to an identity is an identity. -/
theorem hom_map_id_inv {B : C₂} {Y : C₁} (b : B ≅ P.obj Y) :
    b.hom ≫ P.map (𝟙 Y) ≫ b.inv = 𝟙 B := by
  simp

/-- Conjugate maps compose. -/
theorem hom_map_inv_comp {A B E : C₂} {X Y Z : C₁} (a : A ⟶ P.obj X) (φ : X ⟶ Y) (b : B ≅ P.obj Y)
    (ψ : Y ⟶ Z) (e : P.obj Z ⟶ E) :
    (a ≫ P.map φ ≫ b.inv) ≫ b.hom ≫ P.map ψ ≫ e = a ≫ P.map (φ ≫ ψ) ≫ e := by
  simp

/-- Naturality of a conjugate map. -/
theorem hom_map_inv_naturality {A₁ A₂ A₁' A₂' : C₂} {B₁ B₂ B₁' B₂' : C₁} {a₁ : A₁ ⟶ A₁'}
    {a₂ : A₂ ⟶ A₂'} {b₁ : B₁ ⟶ B₁'} {b₂ : B₂ ⟶ B₂'} {m : A₁ ⟶ P.obj B₁} {m' : A₁' ⟶ P.obj B₁'}
    {n : P.obj B₂ ⟶ A₂} {n' : P.obj B₂' ⟶ A₂'} {t : B₁ ⟶ B₂} {t' : B₁' ⟶ B₂'}
    (e₁ : a₁ ≫ m' = m ≫ P.map b₁) (e₂ : P.map b₂ ≫ n' = n ≫ a₂) (e : b₁ ≫ t' = t ≫ b₂) :
    a₁ ≫ m' ≫ P.map t' ≫ n' = (m ≫ P.map t ≫ n) ≫ a₂ := by
  rw [reassoc_of% e₁, ← P.map_comp_assoc, e, P.map_comp_assoc, e₂, Category.assoc, Category.assoc]

/-- The image of a composite, with its outer factors given otherwise. -/
theorem map_comp_comp_eq {A A' B B' : C₁} {x : A ⟶ A'} (t : A' ⟶ B') {y : B' ⟶ B}
    {x' : P.obj A ⟶ P.obj A'} {y' : P.obj B' ⟶ P.obj B} (hx : x' = P.map x) (hy : y' = P.map y) :
    P.map (x ≫ t ≫ y) = x' ≫ P.map t ≫ y' := by
  rw [hx, hy, P.map_comp, P.map_comp]

/-- Two squares with a common conjugate map. -/
theorem comm_of_comp_eq {X₁ X₂ Y₁ Y₂ P₁ P₂ : C₁} {a₁ a₁' : X₁ ⟶ Y₁} {a₂ a₂' : X₂ ⟶ Y₂}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') {b : Y₁ ⟶ P₁} {p : P₁ ⟶ P₂} (c : Y₂ ≅ P₂) {t : Y₁ ⟶ Y₂}
    (ht : b ≫ p ≫ c.inv = t) {n : X₁ ⟶ X₂} (h : a₁' ≫ t = n ≫ a₂') :
    a₁ ≫ b ≫ p = n ≫ a₂ ≫ c.hom := by
  rw [h₁, h₂, ← reassoc_of% h, ← ht]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Isomorphisms

variable {𝒮 : Type u} [Category.{v} 𝒮]

section Points

variable {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} {g : 𝒳 ⟶ 𝒴}

/-- A Cartesian square `S' = S ×_𝒴 𝒳` over a point `y ∈ 𝒴(S)`. -/
structure BaseSquare (g : 𝒳 ⟶ 𝒴) {S : 𝒮} (y : 𝒴.obj (op S)) where
  /-- `S'`. -/
  obj : 𝒮
  /-- `S' → S`. -/
  map : obj ⟶ S
  /-- `S' → 𝒳`. -/
  point : 𝒳.obj (op obj)
  isPullback : IsPullback (yonedaEquiv.symm point) (yoneda.map map) g (yonedaEquiv.symm y)

namespace BaseSquare

/-- A map to `S ×_𝒴 𝒳` is determined by its map to `S` and its point of `𝒳`. -/
theorem hom_ext {S T' : 𝒮} {y : 𝒴.obj (op S)} (a : BaseSquare g y) {k l : T' ⟶ a.obj}
    (h : k ≫ a.map = l ≫ a.map) (hx : 𝒳.map k.op a.point = 𝒳.map l.op a.point) : k = l := by
  apply yoneda.map_injective
  apply a.isPullback.hom_ext
  · have e (m : T' ⟶ a.obj) :
        yoneda.map m ≫ yonedaEquiv.symm a.point = yonedaEquiv.symm (𝒳.map m.op a.point) := by
      rw [yonedaEquiv_symm_map]; rfl
    rw [e, e, hx]
  · rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- The base change of `S ×_𝒴 𝒳` along `f : T → S`. -/
abbrev pull {S T T' : 𝒮} {y : 𝒴.obj (op S)} (a : BaseSquare g y) {f : T ⟶ S} {gT : T' ⟶ T}
    {k : T' ⟶ a.obj} (c : IsPullback k gT a.map f) : BaseSquare g (𝒴.map f.op y) where
  obj := T'
  map := gT
  point := 𝒳.map k.op a.point
  isPullback := by
    rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map]
    exact (c.map yoneda).paste_horiz a.isPullback

/-- Over a map `f : T → S` of points of `𝒴`, the map `T ×_𝒴 𝒳 → S ×_𝒴 𝒳`. -/
theorem exists_hom {T S : 𝒮} (f : T ⟶ S) {yT : 𝒴.obj (op T)} {y : 𝒴.obj (op S)}
    (hy : 𝒴.map f.op y = yT) (b : BaseSquare g yT) (a : BaseSquare g y) :
    ∃ k : b.obj ⟶ a.obj, IsPullback k b.map a.map f ∧ 𝒳.map k.op a.point = b.point := by
  have hyT : yonedaEquiv.symm yT = yoneda.map f ≫ yonedaEquiv.symm y := by
    rw [← hy, yonedaEquiv_symm_map]
    rfl
  obtain ⟨k, hk⟩ := yoneda.map_surjective (a.isPullback.lift (yonedaEquiv.symm b.point)
    (yoneda.map b.map ≫ yoneda.map f) (by rw [b.isPullback.w, hyT, Category.assoc]))
  have h₁ : yoneda.map k ≫ yonedaEquiv.symm a.point = yonedaEquiv.symm b.point := by
    rw [hk, IsPullback.lift_fst]
  have h₂ : yoneda.map k ≫ yoneda.map a.map = yoneda.map b.map ≫ yoneda.map f := by
    rw [hk, IsPullback.lift_snd]
  refine ⟨k, IsPullback.of_map_of_faithful yoneda (IsPullback.of_right ?_ h₂ a.isPullback), ?_⟩
  · rw [h₁, ← hyT]
    exact b.isPullback
  · exact yonedaEquiv.symm.injective ((yonedaEquiv_symm_map k.op a.point).trans h₁)

end BaseSquare

end Points

variable {K : DGStructure Cat.{w₁, u₁}} {D : IndCohData 𝒮 Cat.{w₁, u₁} K}
  {Φ : D.ShriekPseudofunctor} (PF : D.SchemePushforward Φ)

/-- (1.8) on a horizontal composite of squares, at one object. -/
theorem baseChange_paste_app {X'' X' X Y'' Y' Y : 𝒮} {hX : X'' ⟶ X'} {gX : X' ⟶ X} {f'' : X'' ⟶ Y''}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {hY : Y'' ⟶ Y'} {gY : Y' ⟶ Y} (sq₂ : IsPullback hX f'' f' hY)
    (sq₁ : IsPullback gX f' f gY) (h₂ : IndCohData.IsTorIndependent D sq₂)
    (h₁ : IndCohData.IsTorIndependent D sq₁)
    (h : IndCohData.IsTorIndependent D (sq₂.paste_horiz sq₁))
    (N : Φ.toPseudofunctor.obj (.mk (op X))) :
    (PF.baseChange (sq₂.paste_horiz sq₁) h).hom.toNatTrans.app N ≫ (PF.push f'').toFunctor.map
        ((Φ.toPseudofunctor.mapComp' gX.op.toLoc hX.op.toLoc
          (hX ≫ gX).op.toLoc).hom.toNatTrans.app N) =
      (Φ.toPseudofunctor.mapComp' gY.op.toLoc hY.op.toLoc (hY ≫ gY).op.toLoc).hom.toNatTrans.app
          ((PF.push f).toFunctor.obj N) ≫
        (Φ.toPseudofunctor.map hY.op.toLoc).toFunctor.map
          ((PF.baseChange sq₁ h₁).hom.toNatTrans.app N) ≫
        (PF.baseChange sq₂ h₂).hom.toNatTrans.app
          ((Φ.toPseudofunctor.map gX.op.toLoc).toFunctor.obj N) := by
  have e := congrArg (fun η => η.toNatTrans.app N) (PF.baseChange_paste_horiz sq₂ sq₁ h₂ h₁ h)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.associator_hom_app,
    Cat.associator_inv_app, eqToHom_refl, Category.comp_id, Category.id_comp] at e
  exact e

variable {PF} {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} {g : 𝒳 ⟶ 𝒴}

/-- The comparison map of `g_*M` between two points, through a Cartesian square over each. -/
noncomputable def pushHom {T S₁ S₂ T' S₁' S₂' : 𝒮} {f₁ : T ⟶ S₁} {f₂ : T ⟶ S₂} {g₁ : S₁' ⟶ S₁}
    {g₂ : S₂' ⟶ S₂} {gT : T' ⟶ T} {k₁ : T' ⟶ S₁'} {k₂ : T' ⟶ S₂'} {c₁ : IsPullback k₁ gT g₁ f₁}
    {c₂ : IsPullback k₂ gT g₂ f₂} (h₁ : IndCohData.IsTorIndependent D c₁)
    (h₂ : IndCohData.IsTorIndependent D c₂) (M : IndCohLimit Φ 𝒳) {x₁ : 𝒳.obj (op S₁')}
    {x₂ : 𝒳.obj (op S₂')} (hx : 𝒳.map k₁.op x₁ = 𝒳.map k₂.op x₂) :
    (Φ.toPseudofunctor.map f₁.op.toLoc).toFunctor.obj ((PF.push g₁).toFunctor.obj (M.obj S₁' x₁)) ⟶
      (Φ.toPseudofunctor.map f₂.op.toLoc).toFunctor.obj
        ((PF.push g₂).toFunctor.obj (M.obj S₂' x₂)) :=
  (PF.baseChange c₁ h₁).hom.toNatTrans.app _ ≫ (PF.push gT).toFunctor.map (M.hom k₁ k₂ hx) ≫
    (PF.baseChange c₂ h₂).inv.toNatTrans.app _

/-- The comparison maps of `g_*M` are compatible with pullback. -/
theorem pullHom_pushHom {U T S₁ S₂ U' T' S₁' S₂' : 𝒮} {t : U ⟶ T} {f₁ : T ⟶ S₁} {f₂ : T ⟶ S₂}
    {g₁ : S₁' ⟶ S₁} {g₂ : S₂' ⟶ S₂} {gU : U' ⟶ U} {gT : T' ⟶ T} {l : U' ⟶ T'} {k₁ : T' ⟶ S₁'}
    {k₂ : T' ⟶ S₂'} {tf₁ : U ⟶ S₁} {tf₂ : U ⟶ S₂} {lk₁ : U' ⟶ S₁'} {lk₂ : U' ⟶ S₂'}
    (ht₁ : t ≫ f₁ = tf₁) (ht₂ : t ≫ f₂ = tf₂) (hl₁ : l ≫ k₁ = lk₁) (hl₂ : l ≫ k₂ = lk₂)
    {d : IsPullback l gU gT t} {c₁ : IsPullback k₁ gT g₁ f₁} {c₂ : IsPullback k₂ gT g₂ f₂}
    {c₁' : IsPullback lk₁ gU g₁ tf₁} {c₂' : IsPullback lk₂ gU g₂ tf₂}
    (h : IndCohData.IsTorIndependent D d) (h₁ : IndCohData.IsTorIndependent D c₁)
    (h₂ : IndCohData.IsTorIndependent D c₂) (h₁' : IndCohData.IsTorIndependent D c₁')
    (h₂' : IndCohData.IsTorIndependent D c₂') (M : IndCohLimit Φ 𝒳) {x₁ : 𝒳.obj (op S₁')}
    {x₂ : 𝒳.obj (op S₂')} (hx : 𝒳.map k₁.op x₁ = 𝒳.map k₂.op x₂)
    (hx' : 𝒳.map lk₁.op x₁ = 𝒳.map lk₂.op x₂) :
    pullHom (pushHom (PF := PF) h₁ h₂ M hx) t tf₁ tf₂ ht₁ ht₂ = pushHom h₁' h₂' M hx' := by
  subst ht₁ ht₂ hl₁ hl₂
  have e₁ := baseChange_paste_app PF d c₁ h h₁ h₁' (M.obj S₁' x₁)
  have e₂ := baseChange_paste_app PF d c₂ h h₂ h₂' (M.obj S₂' x₂)
  rw [pushHom, pushHom, ← M.pullHom_hom l k₁ k₂ (l ≫ k₁) (l ≫ k₂) rfl rfl hx hx']
  exact map_eq_of_isos (F := (Φ.toPseudofunctor.map t.op.toLoc).toFunctor)
    (P := (PF.push gT).toFunctor) (G := (Φ.toPseudofunctor.map l.op.toLoc).toFunctor)
    (Q := (PF.push gU).toFunctor) (Cat.Hom.toNatIso (PF.baseChange d h))
    ((Cat.Hom.toNatIso (PF.baseChange c₁ h₁)).app (M.obj S₁' x₁))
    ((Cat.Hom.toNatIso (PF.baseChange c₂ h₂)).app (M.obj S₂' x₂))
    ((Cat.Hom.toNatIso (PF.baseChange _ h₁')).app (M.obj S₁' x₁))
    ((Cat.Hom.toNatIso (PF.baseChange _ h₂')).app (M.obj S₂' x₂))
    ((Cat.Hom.toNatIso (Φ.toPseudofunctor.mapComp' f₁.op.toLoc t.op.toLoc (t ≫ f₁).op.toLoc)).app _)
    ((Cat.Hom.toNatIso (Φ.toPseudofunctor.mapComp' f₂.op.toLoc t.op.toLoc (t ≫ f₂).op.toLoc)).app _)
    ((Cat.Hom.toNatIso (Φ.toPseudofunctor.mapComp' k₁.op.toLoc l.op.toLoc (l ≫ k₁).op.toLoc)).app _)
    ((Cat.Hom.toNatIso (Φ.toPseudofunctor.mapComp' k₂.op.toLoc l.op.toLoc (l ≫ k₂).op.toLoc)).app _)
    e₁ e₂ (M.hom k₁ k₂ hx)

variable {hg : IndCohData.IsFlat D g}

variable (hg) in
/-- The comparison maps of `g_*M` do not depend on the chosen Cartesian square over `T`. -/
theorem pushHom_eq {T S₁ S₂ T' T'' : 𝒮} {f₁ : T ⟶ S₁} {f₂ : T ⟶ S₂} {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (a₁ : BaseSquare g y₁) (a₂ : BaseSquare g y₂) {gT : T' ⟶ T}
    {k₁ : T' ⟶ a₁.obj} {k₂ : T' ⟶ a₂.obj} {gT' : T'' ⟶ T} {k₁' : T'' ⟶ a₁.obj} {k₂' : T'' ⟶ a₂.obj}
    (c₁ : IsPullback k₁ gT a₁.map f₁) (c₂ : IsPullback k₂ gT a₂.map f₂)
    (c₁' : IsPullback k₁' gT' a₁.map f₁) (c₂' : IsPullback k₂' gT' a₂.map f₂) (M : IndCohLimit Φ 𝒳)
    (hx : 𝒳.map k₁.op a₁.point = 𝒳.map k₂.op a₂.point)
    (hx' : 𝒳.map k₁'.op a₁.point = 𝒳.map k₂'.op a₂.point) :
    pushHom (PF := PF) (hg a₁.isPullback c₁) (hg a₂.isPullback c₂) M hx =
      pushHom (hg a₁.isPullback c₁') (hg a₂.isPullback c₂') M hx' := by
  obtain ⟨l, e₁, e⟩ : ∃ l, l ≫ k₁ = k₁' ∧ l ≫ gT = gT' :=
    ⟨c₁.lift k₁' gT' c₁'.w, c₁.lift_fst _ _ _, c₁.lift_snd _ _ _⟩
  have e₂ : l ≫ k₂ = k₂' := a₂.hom_ext (by rw [Category.assoc, c₂.w, reassoc_of% e, c₂'.w])
    (by rw [← hx', ← e₁, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
        exact congrArg (𝒳.map l.op) hx.symm)
  have d : IsPullback l gT' gT (𝟙 T) := by
    refine IsPullback.of_right ?_ (by rw [e, Category.comp_id]) c₁
    rw [e₁, Category.id_comp]
    exact c₁'
  exact (pullHom_id _).symm.trans (pullHom_pushHom (Category.id_comp f₁) (Category.id_comp f₂) e₁
    e₂ (hg (a₁.pull c₁).isPullback d) (hg a₁.isPullback c₁) (hg a₂.isPullback c₂) _ _ M hx hx')

variable (PF) in
/-- `(g')_*^IndCoh x'^! M` for a Cartesian square. -/
abbrev pushObj {S : 𝒮} {y : 𝒴.obj (op S)} (a : BaseSquare g y) (M : IndCohLimit Φ 𝒳) :
    Φ.toPseudofunctor.obj (.mk (op S)) :=
  (PF.push a.map).toFunctor.obj (M.obj a.obj a.point)

variable (hs : ∀ {S : 𝒮} (y : 𝒴.obj (op S)), BaseSquare g y)

include hs in
/-- Two Cartesian squares have a common base change over `T`. -/
theorem exists_common {S₁ S₂ T : 𝒮} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (a₁ : BaseSquare g y₁)
    (a₂ : BaseSquare g y₂) : ∃ (T' : 𝒮) (gT : T' ⟶ T) (k₁ : T' ⟶ a₁.obj) (k₂ : T' ⟶ a₂.obj),
      IsPullback k₁ gT a₁.map f₁ ∧ IsPullback k₂ gT a₂.map f₂ ∧
        𝒳.map k₁.op a₁.point = 𝒳.map k₂.op a₂.point := by
  obtain ⟨k₁, c₁, h₁⟩ := BaseSquare.exists_hom f₁ rfl (hs (𝒴.map f₁.op y₁)) a₁
  obtain ⟨k₂, c₂, h₂⟩ := BaseSquare.exists_hom f₂ h.symm (hs (𝒴.map f₁.op y₁)) a₂
  exact ⟨_, _, k₁, k₂, c₁, c₂, h₁.trans h₂.symm⟩

variable (PF hg) in
include hs in
/-- The comparison map of `g_*M`, through any common base change over `T`. -/
theorem exists_comparison {S₁ S₂ T : 𝒮} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (a₁ : BaseSquare g y₁)
    (a₂ : BaseSquare g y₂) (M : IndCohLimit Φ 𝒳) :
    ∃ θ : (Φ.toPseudofunctor.map f₁.op.toLoc).toFunctor.obj (pushObj PF a₁ M) ⟶
        (Φ.toPseudofunctor.map f₂.op.toLoc).toFunctor.obj (pushObj PF a₂ M),
      ∀ {T' : 𝒮} {gT : T' ⟶ T} {k₁ : T' ⟶ a₁.obj} {k₂ : T' ⟶ a₂.obj}
        (c₁ : IsPullback k₁ gT a₁.map f₁) (c₂ : IsPullback k₂ gT a₂.map f₂)
        (hx : 𝒳.map k₁.op a₁.point = 𝒳.map k₂.op a₂.point),
        pushHom (hg a₁.isPullback c₁) (hg a₂.isPullback c₂) M hx = θ := by
  obtain ⟨T', gT, k₁, k₂, c₁, c₂, hx⟩ := exists_common hs f₁ f₂ h a₁ a₂
  exact ⟨_, fun c₁' c₂' hx' => pushHom_eq hg a₁ a₂ c₁' c₂' c₁ c₂ M hx' hx⟩

variable (PF hg) in
/-- The comparison map of `g_*M`. -/
noncomputable def comparison {S₁ S₂ T : 𝒮} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (a₁ : BaseSquare g y₁)
    (a₂ : BaseSquare g y₂) (M : IndCohLimit Φ 𝒳) :
    (Φ.toPseudofunctor.map f₁.op.toLoc).toFunctor.obj (pushObj PF a₁ M) ⟶
      (Φ.toPseudofunctor.map f₂.op.toLoc).toFunctor.obj (pushObj PF a₂ M) :=
  (exists_comparison PF hg hs f₁ f₂ h a₁ a₂ M).choose

theorem pushHom_eq_comparison {S₁ S₂ T : 𝒮} {f₁ : T ⟶ S₁} {f₂ : T ⟶ S₂} {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (a₁ : BaseSquare g y₁)
    (a₂ : BaseSquare g y₂) (M : IndCohLimit Φ 𝒳) {T' : 𝒮} {gT : T' ⟶ T} {k₁ : T' ⟶ a₁.obj}
    {k₂ : T' ⟶ a₂.obj} (c₁ : IsPullback k₁ gT a₁.map f₁) (c₂ : IsPullback k₂ gT a₂.map f₂)
    (hx : 𝒳.map k₁.op a₁.point = 𝒳.map k₂.op a₂.point) :
    pushHom (hg a₁.isPullback c₁) (hg a₂.isPullback c₂) M hx =
      comparison PF hg hs f₁ f₂ h a₁ a₂ M :=
  (exists_comparison PF hg hs f₁ f₂ h a₁ a₂ M).choose_spec c₁ c₂ hx

theorem comparison_self {S T : 𝒮} (f : T ⟶ S) {y : 𝒴.obj (op S)} (a : BaseSquare g y)
    (M : IndCohLimit Φ 𝒳) : comparison PF hg hs f f rfl a a M = 𝟙 _ := by
  obtain ⟨k, c, -⟩ := BaseSquare.exists_hom f rfl (hs (𝒴.map f.op y)) a
  rw [← pushHom_eq_comparison hs rfl a a M c c rfl, pushHom, M.hom_self]
  exact hom_map_id_inv (PF.push _).toFunctor ((Cat.Hom.toNatIso (PF.baseChange c _)).app _)

theorem comparison_comp {S₁ S₂ S₃ T : 𝒮} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) (f₃ : T ⟶ S₃)
    {y₁ : 𝒴.obj (op S₁)} {y₂ : 𝒴.obj (op S₂)} {y₃ : 𝒴.obj (op S₃)}
    (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (h' : 𝒴.map f₂.op y₂ = 𝒴.map f₃.op y₃)
    (a₁ : BaseSquare g y₁) (a₂ : BaseSquare g y₂) (a₃ : BaseSquare g y₃) (M : IndCohLimit Φ 𝒳) :
    comparison PF hg hs f₁ f₂ h a₁ a₂ M ≫ comparison PF hg hs f₂ f₃ h' a₂ a₃ M =
      comparison PF hg hs f₁ f₃ (h.trans h') a₁ a₃ M := by
  obtain ⟨T', gT, k₁, k₂, c₁, c₂, hx⟩ := exists_common hs f₁ f₂ h a₁ a₂
  obtain ⟨k₃, c₃, h₃⟩ := BaseSquare.exists_hom f₃ h'.symm (a₂.pull c₂) a₃
  rw [← pushHom_eq_comparison hs h a₁ a₂ M c₁ c₂ hx, ← pushHom_eq_comparison hs h' a₂ a₃ M c₂ c₃
    h₃.symm, ← pushHom_eq_comparison hs _ a₁ a₃ M c₁ c₃ (hx.trans h₃.symm), pushHom, pushHom,
    pushHom, ← M.hom_comp k₁ k₂ k₃ hx h₃.symm]
  exact hom_map_inv_comp (PF.push gT).toFunctor _ _
    ((Cat.Hom.toNatIso (PF.baseChange c₂ (hg a₂.isPullback c₂))).app _) _ _

theorem pullHom_comparison {S₁ S₂ T U : 𝒮} (t : U ⟶ T) (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) (tf₁ : U ⟶ S₁)
    (tf₂ : U ⟶ S₂) (ht₁ : t ≫ f₁ = tf₁) (ht₂ : t ≫ f₂ = tf₂) {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂)
    (h' : 𝒴.map tf₁.op y₁ = 𝒴.map tf₂.op y₂) (a₁ : BaseSquare g y₁) (a₂ : BaseSquare g y₂)
    (M : IndCohLimit Φ 𝒳) :
    pullHom (comparison PF hg hs f₁ f₂ h a₁ a₂ M) t tf₁ tf₂ ht₁ ht₂ =
      comparison PF hg hs tf₁ tf₂ h' a₁ a₂ M := by
  obtain ⟨T', gT, k₁, k₂, c₁, c₂, hx⟩ := exists_common hs f₁ f₂ h a₁ a₂
  obtain ⟨l, d, -⟩ := BaseSquare.exists_hom t rfl (hs (𝒴.map t.op (𝒴.map f₁.op y₁))) (a₁.pull c₁)
  have c₁' : IsPullback (l ≫ k₁) _ a₁.map tf₁ := ht₁ ▸ d.paste_horiz c₁
  have c₂' : IsPullback (l ≫ k₂) _ a₂.map tf₂ := ht₂ ▸ d.paste_horiz c₂
  have hx' : 𝒳.map (l ≫ k₁).op a₁.point = 𝒳.map (l ≫ k₂).op a₂.point := by
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (𝒳.map l.op) hx
  rw [← pushHom_eq_comparison hs h a₁ a₂ M c₁ c₂ hx,
    ← pushHom_eq_comparison hs h' a₁ a₂ M c₁' c₂' hx']
  exact pullHom_pushHom ht₁ ht₂ rfl rfl (hg (a₁.pull c₁).isPullback d) _ _ _ _ M hx hx'

theorem comparison_naturality {S₁ S₂ T : 𝒮} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (a₁ : BaseSquare g y₁)
    (a₂ : BaseSquare g y₂) {M N : IndCohLimit Φ 𝒳} (φ : M ⟶ N) :
    (Φ.toPseudofunctor.map f₁.op.toLoc).toFunctor.map
        ((PF.push a₁.map).toFunctor.map (φ.hom a₁.obj a₁.point)) ≫
        comparison PF hg hs f₁ f₂ h a₁ a₂ N =
      comparison PF hg hs f₁ f₂ h a₁ a₂ M ≫ (Φ.toPseudofunctor.map f₂.op.toLoc).toFunctor.map
        ((PF.push a₂.map).toFunctor.map (φ.hom a₂.obj a₂.point)) := by
  obtain ⟨T', gT, k₁, k₂, c₁, c₂, hx⟩ := exists_common hs f₁ f₂ h a₁ a₂
  rw [← pushHom_eq_comparison hs h a₁ a₂ M c₁ c₂ hx, ← pushHom_eq_comparison hs h a₁ a₂ N c₁ c₂ hx]
  exact hom_map_inv_naturality (PF.push gT).toFunctor
    ((PF.baseChange c₁ (hg a₁.isPullback c₁)).hom.toNatTrans.naturality (φ.hom a₁.obj a₁.point))
    ((PF.baseChange c₂ (hg a₂.isPullback c₂)).inv.toNatTrans.naturality (φ.hom a₂.obj a₂.point))
    (φ.comm k₁ k₂ hx)

variable (PF hg) in
/-- `(g')_*^IndCoh x'^! M` does not depend on the Cartesian square over a point. -/
noncomputable def pushObjIso {S : 𝒮} {y : 𝒴.obj (op S)} (a b : BaseSquare g y)
    (M : IndCohLimit Φ 𝒳) : pushObj PF a M ≅ pushObj PF b M :=
  let i := Cat.Hom.toNatIso (Φ.toPseudofunctor.mapId (.mk (op S)))
  (i.app _).symm ≪≫
    { hom := comparison PF hg hs (𝟙 S) (𝟙 S) rfl a b M
      inv := comparison PF hg hs (𝟙 S) (𝟙 S) rfl b a M
      hom_inv_id := (comparison_comp hs _ _ _ rfl rfl a b a M).trans (comparison_self hs _ a M)
      inv_hom_id := (comparison_comp hs _ _ _ rfl rfl b a b M).trans (comparison_self hs _ b M) } ≪≫
    i.app _

theorem map_pushObjIso {S T : 𝒮} (f : T ⟶ S) {y : 𝒴.obj (op S)} (a b : BaseSquare g y)
    (M : IndCohLimit Φ 𝒳) :
    (Φ.toPseudofunctor.map f.op.toLoc).toFunctor.map (pushObjIso PF hg hs a b M).hom =
      comparison PF hg hs f f rfl a b M := by
  rw [← pullHom_comparison hs f (𝟙 S) (𝟙 S) f f (Category.comp_id f) (Category.comp_id f) rfl rfl]
  exact map_comp_comp_eq (Φ.toPseudofunctor.map f.op.toLoc).toFunctor
    (comparison PF hg hs (𝟙 S) (𝟙 S) rfl a b M)
    (Φ.toPseudofunctor.mapComp'_id_comp_hom_app f.op.toLoc (pushObj PF a M))
    (Φ.toPseudofunctor.mapComp'_id_comp_inv_app f.op.toLoc (pushObj PF b M))

/-- The functor `g_*^IndCoh` for a flat schematic map `g : 𝒳 → 𝒴`. -/
noncomputable def pushFunctor (PF : D.SchemePushforward Φ) (hg : IndCohData.IsFlat D g)
    (hs : ∀ {S : 𝒮} (y : 𝒴.obj (op S)), BaseSquare g y) : IndCohLimit Φ 𝒳 ⥤ IndCohLimit Φ 𝒴 where
  obj M :=
    { obj _ y := pushObj PF (hs y) M
      hom _ _ _ f₁ f₂ y₁ y₂ h := comparison PF hg hs f₁ f₂ h (hs y₁) (hs y₂) M
      pullHom_hom := fun _ _ _ _ t f₁ f₂ tf₁ tf₂ ht₁ ht₂ _ _ h h' =>
        pullHom_comparison hs t f₁ f₂ tf₁ tf₂ ht₁ ht₂ h h' _ _ M
      hom_self := fun _ _ f _ => comparison_self hs f _ M
      hom_comp := fun _ _ _ _ f₁ f₂ f₃ _ _ _ h h' => comparison_comp hs f₁ f₂ f₃ h h' _ _ _ M }
  map φ :=
    { hom _ y := (PF.push (hs y).map).toFunctor.map (φ.hom _ _)
      comm := fun _ _ _ f₁ f₂ _ _ h => comparison_naturality (hg := hg) hs f₁ f₂ h _ _ φ }
  map_id _ := Pseudofunctor.PresheafLimit.Hom.ext (funext fun _ => funext fun _ =>
    CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := Pseudofunctor.PresheafLimit.Hom.ext (funext fun _ => funext fun _ =>
    CategoryTheory.Functor.map_comp _ _ _)

/-- `g_*^IndCoh` for a flat schematic map `g : 𝒳 → 𝒴`. -/
noncomputable def schematicPush (PF : D.SchemePushforward Φ) (hg : IndCohData.IsFlat D g)
    (hs : ∀ {S : 𝒮} (y : 𝒴.obj (op S)), BaseSquare g y) : SchematicIndCohPush PF g hg where
  functor := pushFunctor PF hg hs
  base _ y := (hs y).obj
  baseMap _ y := (hs y).map
  basePoint _ y := (hs y).point
  isPullback _ y := (hs y).isPullback
  iso {S S'} y g' x' sq := NatIso.ofComponents (F := pushFunctor PF hg hs ⋙ evalAt Φ 𝒴 S y)
    (G := evalAt Φ 𝒳 S' x' ⋙ (PF.push g').toFunctor)
    (fun M => pushObjIso PF hg hs (hs y) ⟨_, g', x', sq⟩ M) fun φ => hom_map_inv_naturality (𝟭 _)
      ((Φ.toPseudofunctor.mapId (.mk (op S))).inv.toNatTrans.naturality _)
      ((Φ.toPseudofunctor.mapId (.mk (op S))).hom.toNatTrans.naturality _)
      (comparison_naturality (hg := hg) hs (𝟙 S) (𝟙 S) rfl (hs y) ⟨_, g', x', sq⟩ φ)
  iso_comm f₁ f₂ y₁ y₂ h g₁ g₂ x₁ x₂ sq₁ sq₂ _ _ _ c₁ c₂ hx M :=
    comm_of_comp_eq (map_pushObjIso hs f₁ (hs y₁) ⟨_, g₁, x₁, sq₁⟩ M)
      (map_pushObjIso hs f₂ (hs y₂) ⟨_, g₂, x₂, sq₂⟩ M)
      ((Cat.Hom.toNatIso (PF.baseChange c₂ (hg sq₂ c₂))).app _)
      (pushHom_eq_comparison hs h ⟨_, g₁, x₁, sq₁⟩ ⟨_, g₂, x₂, sq₂⟩ M c₁ c₂ hx)
      ((comparison_comp hs f₁ f₁ f₂ rfl h _ _ _ M).trans
        (comparison_comp hs f₁ f₂ f₂ h rfl _ _ _ M).symm)

end ComplementaryLemmas.SchematicPushforward
