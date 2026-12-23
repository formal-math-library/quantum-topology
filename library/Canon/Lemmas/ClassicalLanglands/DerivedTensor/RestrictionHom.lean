import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf

/-!
# Homomorphisms out of a relative bimodule and restriction to opens

Let `T` be a relative bimodule along `f : X ⟶ Y`, let `V` be open in `Y` and `U = f⁻¹V`. A
compatible family on the opens inside `f⁻¹V'`, for `V' ⊆ V`, only involves opens of `U`, so
`Hom_S(T, N)|V` is `Hom_{S|U}(T|U, N|U)`. The case `f = 𝟙`, `U = V` is included.

## Main results

* `ClassicalLanglands.RelativeBimodule.homRestrictIso`,
  `ClassicalLanglands.RelativeBimodule.sheafHomRestrictIso`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {U : Opens X} {V : Opens Y}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj V}

lemma le_map_of_openImage_le_openImage (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
    {U' : Opens ((Opens.toTopCat X).obj U)} {V' : Opens ((Opens.toTopCat Y).obj V)}
    (h : (openImage U).obj U' ≤ (Opens.map f).obj ((openImage V).obj V')) :
    U' ≤ (Opens.map g).obj V' := fun y hy => by
  obtain ⟨z, hz, hzy⟩ := h ⟨y, hy, rfl⟩
  have e : V.inclusion' (g y) = f (U.inclusion' y) := congr($w y)
  exact show g y ∈ V' from V.isOpenEmbedding.injective (hzy.trans e.symm) ▸ hz

lemma le_openImage_map_of_le {W : Opens X} (h : W ≤ U) :
    W ≤ (openImage U).obj ((Opens.map U.inclusion').obj W) :=
  fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩

lemma le_of_le_map_openImage (hUV : (Opens.map f).obj V ≤ U)
    {V' : Opens ((Opens.toTopCat Y).obj V)} (W : Inside f ((openImage V).obj V')) : W.1 ≤ U :=
  fun x hx => hUV (by
    obtain ⟨z, _, hzx⟩ := W.2 hx
    exact show f x ∈ V from hzx ▸ z.2)

/-- An open inside `f⁻¹V'`, seen as an open of `U`. -/
abbrev insideTrace (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
    {V' : Opens ((Opens.toTopCat Y).obj V)} (W : Inside f ((openImage V).obj V')) : Inside g V' :=
  ⟨(Opens.map U.inclusion').obj W.1,
    le_map_of_openImage_le_openImage w ((openImage_obj_map_le U W.1).trans W.2)⟩

/-- An open of `U` inside `g⁻¹V'`, seen as an open of `X`. -/
abbrev insideImage (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
    {V' : Opens ((Opens.toTopCat Y).obj V)} (W : Inside g V') :
    Inside f ((openImage V).obj V') :=
  ⟨(openImage U).obj W.1, openImage_le_map w W.2⟩

variable {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (T : RelativeBimodule f S R) (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
  (hUV : (Opens.map f).obj V ≤ U) (N : PresheafOfModules.{u} S)
  (V' : Opens ((Opens.toTopCat Y).obj V))

/-- A family on the opens inside `f⁻¹V'`, on the images of opens of `U`. -/
def homRestrictTo :
    T.homSections N ((openImage V).obj V') →+
      (T.restrictOpen w).homSections ((restrictPresheaf U S).obj N) V' :=
  AddMonoidHom.mk' (fun φ =>
    ⟨fun W =>
      { toFun := fun t => φ.1 (insideImage w W) t
        map_add' := fun t t' => map_add (φ.1 (insideImage w W)) t t'
        map_smul' := fun s t => LinearMap.map_smul (φ.1 (insideImage w W)) s t },
      fun W W' i t => φ.2 (insideImage w W) (insideImage w W') ((openImage U).map i) t⟩)
    fun _ _ => Subtype.ext (funext fun _ => LinearMap.ext fun _ => rfl)

/-- The value on an open inside `f⁻¹V'` of a family on opens of `U`. -/
def homExtendValue (ψ : (T.restrictOpen w).homSections ((restrictPresheaf U S).obj N) V')
    (W : Inside f ((openImage V).obj V')) :
    T.carrier.obj (op W.1) →+ N.obj (op W.1) :=
  AddMonoidHom.mk' (fun t =>
      N.map (homOfLE (le_openImage_map_of_le (le_of_le_map_openImage hUV W))).op
        (ψ.1 (insideTrace w W) (T.res (homOfLE (openImage_obj_map_le U W.1)) t)))
    fun t t' => by
      erw [map_add, LinearMap.map_add (ψ.1 (insideTrace w W))]
      exact map_add _ _ _

lemma homExtendValue_smul (ψ : (T.restrictOpen w).homSections ((restrictPresheaf U S).obj N) V')
    (W : Inside f ((openImage V).obj V')) (s : S.obj (op W.1)) (t : T.carrier.obj (op W.1)) :
    T.homExtendValue w hUV N V' ψ W (s • t) = s • T.homExtendValue w hUV N V' ψ W t := by
  let a : (op W.1) ⟶ op ((openImage U).obj ((Opens.map U.inclusion').obj W.1)) :=
    (homOfLE (openImage_obj_map_le U W.1)).op
  let b : op ((openImage U).obj ((Opens.map U.inclusion').obj W.1)) ⟶ op W.1 :=
    (homOfLE (le_openImage_map_of_le (le_of_le_map_openImage hUV W))).op
  let y : T.carrier.obj (op ((openImage U).obj ((Opens.map U.inclusion').obj W.1))) :=
    T.res (homOfLE (openImage_obj_map_le U W.1)) t
  let s' : S.obj (op ((openImage U).obj ((Opens.map U.inclusion').obj W.1))) := (S.map a).hom s
  let z : N.obj (op ((openImage U).obj ((Opens.map U.inclusion').obj W.1))) :=
    ψ.1 (insideTrace w W) y
  refine (congrArg (fun x => N.map b (ψ.1 (insideTrace w W) x))
    (T.res_smul (homOfLE (openImage_obj_map_le U W.1)) s t)).trans ?_
  refine (congrArg (N.map b)
    (LinearMap.map_smul (ψ.1 (insideTrace w W)) s' y)).trans ?_
  refine (N.map_smul b s' z).trans ?_
  exact congrArg (HSMul.hSMul · (T.homExtendValue w hUV N V' ψ W t))
    (map_map_eq_self_ring S a b s)

/-- A family on opens of `U`, on all opens inside `f⁻¹V'`. -/
def homExtend (ψ : (T.restrictOpen w).homSections ((restrictPresheaf U S).obj N) V') :
    T.homSections N ((openImage V).obj V') :=
  ⟨fun W =>
    { toFun := T.homExtendValue w hUV N V' ψ W
      map_add' := fun t t' => map_add _ t t'
      map_smul' := fun s t => T.homExtendValue_smul w hUV N V' ψ W s t },
    fun W W' i t => by
      let j : (Opens.map U.inclusion').obj W'.1 ⟶ (Opens.map U.inclusion').obj W.1 :=
        (Opens.map U.inclusion').map i
      let b := (homOfLE (le_openImage_map_of_le (le_of_le_map_openImage hUV W))).op
      let b' := (homOfLE (le_openImage_map_of_le (le_of_le_map_openImage hUV W'))).op
      let z : N.obj (op ((openImage U).obj ((Opens.map U.inclusion').obj W.1))) :=
        ψ.1 (insideTrace w W) (T.res (homOfLE (openImage_obj_map_le U W.1)) t)
      change N.map b' (ψ.1 (insideTrace w W')
          (T.res (homOfLE (openImage_obj_map_le U W'.1)) (T.res i t))) = N.map i.op (N.map b z)
      refine Eq.trans ?_ (map_map_eq_map_map S N ((openImage U).map j).op b' b i.op z)
      refine congrArg (N.map b') (Eq.trans ?_
        (ψ.2 (insideTrace w W) (insideTrace w W') j
          (T.res (homOfLE (openImage_obj_map_le U W.1)) t)))
      exact congrArg (ψ.1 (insideTrace w W'))
        (map_map_eq_map_map S T.carrier _ _ _ _ t)⟩

lemma homExtend_restrictTo (φ : T.homSections N ((openImage V).obj V')) :
    T.homExtend w hUV N V' (T.homRestrictTo w N V' φ) = φ :=
  T.homSections_ext fun W t =>
    (congrArg (N.map (homOfLE (le_openImage_map_of_le (le_of_le_map_openImage hUV W))).op)
      (φ.2 W (insideImage w (insideTrace w W)) (homOfLE (openImage_obj_map_le U W.1)) t)).trans
      (map_map_eq_self S N _ _ (φ.1 W t))

lemma homRestrictTo_extend
    (ψ : (T.restrictOpen w).homSections ((restrictPresheaf U S).obj N) V') :
    T.homRestrictTo w N V' (T.homExtend w hUV N V' ψ) = ψ :=
  (T.restrictOpen w).homSections_ext fun W t => by
    let i : (Opens.map U.inclusion').obj ((openImage U).obj W.1) ⟶ W.1 :=
      homOfLE fun y hy => by
        obtain ⟨z, hz, hzy⟩ := hy
        exact U.isOpenEmbedding.injective hzy ▸ hz
    refine (congrArg (N.map (homOfLE (le_openImage_map_of_le
      (le_of_le_map_openImage hUV (insideImage w W)))).op)
      (ψ.2 W (insideTrace w (insideImage w W)) i t)).trans ?_
    exact map_map_eq_self S N ((openImage U).map i).op _ (ψ.1 W t)

/-- Sections of `Hom_S(T, N)` over an open of `V` are those of `Hom_{S|U}(T|U, N|U)`. -/
def homRestrictEquiv :
    ((restrictPresheaf V R).obj (T.homObj N)).obj (op V') ≃ₗ[(restrictRing V R).obj (op V')]
      ((T.restrictOpen w).homObj ((restrictPresheaf U S).obj N)).obj (op V') where
  toFun := T.homRestrictTo w N V'
  invFun := T.homExtend w hUV N V'
  left_inv := T.homExtend_restrictTo w hUV N V'
  right_inv := T.homRestrictTo_extend w hUV N V'
  map_add' x y := map_add (T.homRestrictTo w N V') x y
  map_smul' _ _ := (T.restrictOpen w).homSections_ext fun _ _ => rfl

/-- `homRestrictEquiv` between values of presheaves of modules. -/
def homRestrictApp (V' : (Opens ((Opens.toTopCat Y).obj V))ᵒᵖ) :
    ((T.hom ⋙ restrictPresheaf V R).obj N).obj V' ≅
      ((restrictPresheaf U S ⋙ (T.restrictOpen w).hom).obj N).obj V' :=
  (T.homRestrictEquiv w hUV N V'.unop).toModuleIso

/-- `Hom_S(T, -)` commutes with restriction, on presheaves. -/
def homRestrictIso :
    T.hom ⋙ restrictPresheaf V R ≅ restrictPresheaf U S ⋙ (T.restrictOpen w).hom :=
  NatIso.ofComponents
    (fun N => PresheafOfModules.isoMk (T.homRestrictApp w hUV N)
      fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
        (T.restrictOpen w).homSections_ext fun _ _ => rfl))
    fun _ => (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <|
      funext fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
        (T.restrictOpen w).homSections_ext fun _ _ => rfl)

end ClassicalLanglands.RelativeBimodule

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {U : Opens X} {V : Opens Y}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj V}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj) (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
  (hUV : (Opens.map f).obj V ≤ U)

/-- Squares of sheaves of modules commute if they do on the underlying presheaves. -/
lemma comp_eq_comp_of_commSq {N₁ N₂ N₃ N₄ : SheafOfModules.{u} R} {a : N₁ ⟶ N₂} {b : N₂ ⟶ N₄}
    {a' : N₁ ⟶ N₃} {b' : N₃ ⟶ N₄} (h : CommSq a.val a'.val b.val b'.val) : a ≫ b = a' ≫ b' :=
  SheafOfModules.hom_ext h.w

/-- **Locality of internal homomorphisms**: `Hom_S(T, N)|V` is `Hom_{S|U}(T|U, N|U)` for
`U = f⁻¹V`. -/
def sheafHomRestrictIso :
    T.sheafHom ⋙ restrictModules V R ≅
      restrictModules U S ⋙ (T.restrictSheafOpen w).sheafHom :=
  NatIso.ofComponents
    (fun N => (SheafOfModules.fullyFaithfulForget _).preimageIso
      ((T.homRestrictIso w hUV).app N.val))
    fun φ => by
      have h := CommSq.mk ((T.homRestrictIso w hUV).hom.naturality φ.val)
      exact comp_eq_comp_of_commSq h

end ClassicalLanglands.RelativeBimodule
