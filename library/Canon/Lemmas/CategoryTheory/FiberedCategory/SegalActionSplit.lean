import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalAction

/-!
# Splitting the action of a word

When a word is cut into a left and a right part, it acts as the right part followed by the left
part.  The comparison is natural in morphisms of cuts, it is associative for a word cut twice,
and a part whose two arrows to `o` agree acts as the identity.

## Main definitions

* `CategoryTheory.SegalAction.Cut`: a cut of a word.
* `CategoryTheory.SegalAction.splitIso`: the comparison.
* `CategoryTheory.SegalAction.unitIso`: the action of an empty word.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- A cut of the word `W` into `L` and `R`: two cocartesian arrows under `W.obj` whose bases
share an endpoint and have the other two endpoints of `W`. -/
structure Cut (W L R : Word q o T) where
  /-- The arrow to the left part. -/
  left : W.obj ⟶ L.obj
  /-- The arrow to the right part. -/
  right : W.obj ⟶ R.obj
  /-- The left part starts where the word starts. -/
  left_s : q.map left ≫ L.s = W.s
  /-- The parts meet. -/
  left_t : q.map left ≫ L.t = q.map right ≫ R.s
  /-- The right part ends where the word ends. -/
  right_t : q.map right ≫ R.t = W.t
  /-- The arrow to the left part is cocartesian. -/
  cocartesian_left : q.IsStronglyCocartesian (q.map left) left
  /-- The arrow to the right part is cocartesian. -/
  cocartesian_right : q.IsStronglyCocartesian (q.map right) right

variable (hr : IsTensored q r o T)

section Split

variable {W L R : Word q o T} (c : Cut W L R) (m : (r ⋙ q).Fiber o)

/-- The arrow from the pair of a word to that of its right part. -/
noncomputable def splitRight : hr.pair W m ⟶ hr.pair R m :=
  haveI : (r ⋙ q).IsHomLift (q.map c.right ≫ R.t) (hr.proj W m) := by
    rw [c.right_t]; infer_instance
  hr.toPair R m (q.map c.right) ((hr.wordIso W m).hom ≫ c.right) (hr.proj W m)

instance : (r ⋙ q).IsHomLift (q.map c.right) (splitRight hr c m) := by
  unfold splitRight; infer_instance

@[reassoc (attr := simp)]
theorem map_splitRight :
    r.map (splitRight hr c m) ≫ (hr.wordIso R m).hom = (hr.wordIso W m).hom ≫ c.right := by
  simp [splitRight]

@[reassoc (attr := simp)]
theorem splitRight_proj : splitRight hr c m ≫ hr.proj R m = hr.proj W m := by
  simp [splitRight]

/-- The arrow from the pair of a word to that of its left part and the value of the right one. -/
noncomputable def splitLeft : hr.pair W m ⟶ hr.pair L (hr.valueFiber R m) :=
  haveI : (r ⋙ q).IsHomLift (q.map c.left ≫ L.t) (splitRight hr c m ≫ hr.toValue R m) := by
    rw [c.left_t]; infer_instance
  hr.toPair L (hr.valueFiber R m) (q.map c.left) ((hr.wordIso W m).hom ≫ c.left)
    (splitRight hr c m ≫ hr.toValue R m)

instance : (r ⋙ q).IsHomLift (q.map c.left) (splitLeft hr c m) := by
  unfold splitLeft; infer_instance

@[reassoc (attr := simp)]
theorem map_splitLeft :
    r.map (splitLeft hr c m) ≫ (hr.wordIso L (hr.valueFiber R m)).hom =
      (hr.wordIso W m).hom ≫ c.left := by
  simp [splitLeft]

@[reassoc (attr := simp)]
theorem splitLeft_proj :
    splitLeft hr c m ≫ hr.proj L (hr.valueFiber R m) =
      splitRight hr c m ≫ hr.toValue R m := by
  simp [splitLeft]

instance : (r ⋙ q).IsHomLift W.s (splitLeft hr c m ≫ hr.toValue L (hr.valueFiber R m)) := by
  rw [← c.left_s]; infer_instance

/-- The comparison of the value of a word with the value of its parts. -/
noncomputable def split : hr.valueFiber W m ⟶ hr.valueFiber L (hr.valueFiber R m) :=
  hr.valueDesc W m (Z := hr.valueFiber L (hr.valueFiber R m))
    (splitLeft hr c m ≫ hr.toValue L (hr.valueFiber R m))

@[reassoc (attr := simp)]
theorem toValue_split :
    hr.toValue W m ≫ Fiber.fiberInclusion.map (split hr c m) =
      splitLeft hr c m ≫ hr.toValue L (hr.valueFiber R m) :=
  hr.toValue_valueDesc W m _

/-- An arrow into a pair whose image is, up to the identification, a cocartesian arrow. -/
theorem isStronglyCocartesian_of_map_comp {V U : Word q o T} (g : V.obj ⟶ U.obj)
    [q.IsStronglyCocartesian (q.map g) g] {k n : (r ⋙ q).Fiber o}
    (φ : hr.pair V k ⟶ hr.pair U n)
    (h : r.map φ ≫ (hr.wordIso U n).hom = (hr.wordIso V k).hom ≫ g) :
    q.IsStronglyCocartesian (q.map g) (r.map φ) := by
  have e : r.map φ = ((hr.wordIso V k).hom ≫ g) ≫ (hr.wordIso U n).inv := by
    rw [← h, assoc, Iso.hom_inv_id, comp_id]
  have : q.IsStronglyCocartesian (𝟙 (q.obj V.obj)) (hr.wordIso V k).hom := inferInstance
  have : q.IsStronglyCocartesian (𝟙 (q.obj U.obj)) (hr.wordIso U n).inv :=
    IsStronglyCocartesian.of_isIso _ _ _
  rw [e, show q.map g = (𝟙 _ ≫ q.map g) ≫ 𝟙 _ by simp]
  infer_instance

instance isIso_split : IsIso (split hr c m) := by
  have := c.cocartesian_left
  have := c.cocartesian_right
  have hR : (r ⋙ q).IsStronglyCocartesian (q.map c.right) (splitRight hr c m) :=
    hr.isStronglyCocartesian_toPair R m _ _
      (isStronglyCocartesian_of_map_comp hr c.right _ (map_splitRight hr c m))
      (by rw [c.right_t, splitRight_proj]; infer_instance)
  have hL : (r ⋙ q).IsStronglyCocartesian (q.map c.left) (splitLeft hr c m) :=
    hr.isStronglyCocartesian_toPair L (hr.valueFiber R m) _ _
      (isStronglyCocartesian_of_map_comp hr c.left _ (map_splitLeft hr c m))
      (by rw [c.left_t, splitLeft_proj]; infer_instance)
  have : (r ⋙ q).IsStronglyCocartesian W.s
      (splitLeft hr c m ≫ hr.toValue L (hr.valueFiber R m)) := by
    rw [← c.left_s]; infer_instance
  exact hr.isIso_valueDesc W m (splitLeft hr c m ≫ hr.toValue L (hr.valueFiber R m))

end Split

/-- The comparison is natural in morphisms of cuts. -/
theorem valueMap_comp_split {W L R W' L' R' : Word q o T} (c : Cut W L R) (c' : Cut W' L' R')
    (h : W ⟶ W') (hl : L ⟶ L') (hrr : R ⟶ R') (el : c.left ≫ hl.hom = h.hom ≫ c'.left)
    (er : c.right ≫ hrr.hom = h.hom ≫ c'.right) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    valueMap hr h g ≫ split hr c' n =
      split hr c m ≫ valueMap hr hl (valueMap hr hrr g) := by
  refine hr.value_hom_ext W m ?_
  have eR : pairMap hr h g ≫ splitRight hr c' n = splitRight hr c m ≫ pairMap hr hrr g :=
    hr.pair_hom_ext R' n
      (by simp [← cancel_mono (hr.wordIso R' n).hom, er])
      (by simp)
  have eL : pairMap hr h g ≫ splitLeft hr c' n =
      splitLeft hr c m ≫ pairMap hr hl (valueMap hr hrr g) :=
    hr.pair_hom_ext L' (hr.valueFiber R' n)
      (by simp [← cancel_mono (hr.wordIso L' (hr.valueFiber R' n)).hom, el])
      (by simp [reassoc_of% eR])
  simp [reassoc_of% eL]

/-- The action of a word as that of its two parts. -/
noncomputable def splitIso {W L R : Word q o T} (c : Cut W L R) :
    act hr W ≅ act hr R ⋙ act hr L :=
  NatIso.ofComponents (fun m => @asIso _ _ _ _ (split hr c m) (isIso_split hr c m)) fun g => by
    change valueMap hr (𝟙 W) g ≫ split hr c _ =
      split hr c _ ≫ valueMap hr (𝟙 L) (valueMap hr (𝟙 R) g)
    exact valueMap_comp_split hr c c (𝟙 W) (𝟙 L) (𝟙 R) (comp_id _ |>.trans (id_comp _).symm)
      (comp_id _ |>.trans (id_comp _).symm) g

/-- The two ways of cutting a word into three parts agree. -/
theorem split_assoc {W U Z A B V : Word q o T} (c₁ : Cut W U Z) (cU : Cut U A B)
    (c₂ : Cut W A V) (cV : Cut V B Z) (e₁ : c₁.left ≫ cU.left = c₂.left)
    (e₂ : c₁.left ≫ cU.right = c₂.right ≫ cV.left) (e₃ : c₁.right = c₂.right ≫ cV.right)
    (m : (r ⋙ q).Fiber o) :
    split hr c₁ m ≫ split hr cU (hr.valueFiber Z m) =
      split hr c₂ m ≫ valueMap hr (𝟙 A) (split hr cV m) := by
  refine hr.value_hom_ext W m ?_
  have eZ : splitRight hr c₁ m = splitRight hr c₂ m ≫ splitRight hr cV m :=
    hr.pair_hom_ext Z m
      (by simp [← cancel_mono (hr.wordIso Z m).hom, e₃])
      (by simp)
  have eB : splitLeft hr c₁ m ≫ splitRight hr cU (hr.valueFiber Z m) =
      splitRight hr c₂ m ≫ splitLeft hr cV m :=
    hr.pair_hom_ext B (hr.valueFiber Z m)
      (by simp [← cancel_mono (hr.wordIso B (hr.valueFiber Z m)).hom, e₂])
      (by simp [eZ])
  have eA : splitLeft hr c₁ m ≫ splitLeft hr cU (hr.valueFiber Z m) =
      splitLeft hr c₂ m ≫ pairMap hr (𝟙 A) (split hr cV m) :=
    hr.pair_hom_ext A (hr.valueFiber B (hr.valueFiber Z m))
      (by
        rw [← cancel_mono (hr.wordIso A (hr.valueFiber B (hr.valueFiber Z m))).hom]
        simp only [r.map_comp, assoc, map_splitLeft, map_splitLeft_assoc, map_pairMap, e₁]
        exact congrArg _ (comp_id _).symm)
      (by simp [reassoc_of% eB])
  simp [reassoc_of% eA]

section Unit

variable {W : Word q o T} (h : W.s = W.t) (m : (r ⋙ q).Fiber o)

include h in
theorem isStronglyCocartesian_proj : (r ⋙ q).IsStronglyCocartesian W.s (hr.proj W m) := by
  rw [h]; infer_instance

/-- The comparison of the value of a word with equal endpoints with the object acted on. -/
noncomputable def unitHom : hr.valueFiber W m ⟶ m :=
  haveI := isStronglyCocartesian_proj hr h m
  hr.valueDesc W m (Z := m) (hr.proj W m)

@[reassoc (attr := simp)]
theorem toValue_unitHom :
    hr.toValue W m ≫ Fiber.fiberInclusion.map (unitHom hr h m) = hr.proj W m :=
  haveI := isStronglyCocartesian_proj hr h m
  hr.toValue_valueDesc W m _

instance isIso_unitHom : IsIso (unitHom hr h m) :=
  haveI := isStronglyCocartesian_proj hr h m
  hr.isIso_valueDesc W m _

/-- The comparison with the object acted on is natural. -/
theorem valueMap_unitHom {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    valueMap hr (𝟙 W) g ≫ unitHom hr h n = unitHom hr h m ≫ g := by
  refine hr.value_hom_ext W m ?_
  simp

/-- An empty word acts as the identity. -/
noncomputable def unitIso : act hr W ≅ 𝟭 _ :=
  NatIso.ofComponents (fun m => @asIso _ _ _ _ (unitHom hr h m) (isIso_unitHom hr h m)) fun g => valueMap_unitHom hr h g

end Unit

/-- Cutting off an empty word on the left. -/
theorem split_unitHom {W L R : Word q o T} (c : Cut W L R) (h : L.s = L.t) (k : W ⟶ R)
    (hk : k.hom = c.right) (m : (r ⋙ q).Fiber o) :
    split hr c m ≫ unitHom hr h (hr.valueFiber R m) = valueMap hr k (𝟙 m) := by
  refine hr.value_hom_ext W m ?_
  have e : splitRight hr c m = pairMap hr k (𝟙 m) :=
    hr.pair_hom_ext R m (by simp [← cancel_mono (hr.wordIso R m).hom, hk]) (by simp)
  simp [e]

/-- Cutting off an empty word on the right. -/
theorem split_valueMap_unitHom {W L R : Word q o T} (c : Cut W L R) (h : R.s = R.t) (k : W ⟶ L)
    (hk : k.hom = c.left) (m : (r ⋙ q).Fiber o) :
    split hr c m ≫ valueMap hr (𝟙 L) (unitHom hr h m) = valueMap hr k (𝟙 m) := by
  refine hr.value_hom_ext W m ?_
  have e : splitLeft hr c m ≫ pairMap hr (𝟙 L) (unitHom hr h m) = pairMap hr k (𝟙 m) :=
    hr.pair_hom_ext L m
      (by
        rw [← cancel_mono (hr.wordIso L m).hom]
        simp only [r.map_comp, assoc, map_splitLeft_assoc, map_pairMap, hk]
        exact congrArg _ (comp_id _))
      (by simp)
  simp [reassoc_of% e]

end CategoryTheory.SegalAction
