/-
The little cubes as an operad whose operations have finite sets of inputs.
-/
import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter
import Canon.InfinityCat.LittleCubesOperad

/-!
# The operad of little cubes

The little `k`-cubes form a topological operad with a space of operations for every finite set of
inputs. Its operators are the morphisms of the category `InfinityCat.CubeFam k` of families of
cubes: the spaces of morphisms are homeomorphic, compatibly with identities and composition.

* `ComplementaryLemmas.FiniteSetOperad.littleCubes`: the operad.
* `ComplementaryLemmas.FiniteSetOperad.operatorsHomeomorph`: its spaces of operators.
-/

open CategoryTheory InfinityCat

namespace ComplementaryLemmas.FiniteSetOperad

variable {k : ℕ}

/-- A rectilinear embedding takes disjoint little cubes to disjoint little cubes. -/
theorem disjoint_image_comp (c : RectEmb k) {a b : RectEmb k} (h : Disjoint a.image b.image) :
    Disjoint (c.comp a).image (c.comp b).image := by
  have e (a : RectEmb k) : (c.comp a).image = c.toFun '' a.image := by
    rw [RectEmb.image, RectEmb.image, Set.image_image]
    exact Set.image_congr fun x _ => c.toFun_comp a x
  rwa [e, e, Set.disjoint_image_iff c.toFun_injective]

/-- Families of rectilinear embeddings, one for each element of a set, with disjoint images. -/
def IsDisjoint {S : Type} (c : S → RectEmb k) : Prop :=
  Pairwise fun s t => Disjoint (c s).image (c t).image

/-- The composite of families of rectilinear embeddings. -/
def compCubes {S T : Type} (φ : S → T) (c : T → RectEmb k) (d : ∀ t, {s // φ s = t} → RectEmb k) :
    S → RectEmb k :=
  fun s => (c (φ s)).comp (d (φ s) ⟨s, rfl⟩)

theorem compCubes_apply {S T : Type} (φ : S → T) (c : T → RectEmb k)
    (d : ∀ t, {s // φ s = t} → RectEmb k) (s : S) {t : T} (h : φ s = t) :
    compCubes φ c d s = (c t).comp (d t ⟨s, h⟩) := by
  subst h
  rfl

theorem isDisjoint_compCubes {S T : Type} {φ : S → T} {c : T → RectEmb k}
    {d : ∀ t, {s // φ s = t} → RectEmb k} (hc : IsDisjoint c) (hd : ∀ t, IsDisjoint (d t)) :
    IsDisjoint (compCubes φ c d) := by
  intro s t h
  by_cases e : φ s = φ t
  · rw [compCubes_apply φ c d s e]
    exact disjoint_image_comp _ (hd (φ t) fun h' => h (congrArg Subtype.val h'))
  · exact (hc e).mono (RectEmb.image_comp_subset _ _) (RectEmb.image_comp_subset _ _)

variable (k) in
/-- The space of the families of rectilinear embeddings with disjoint images. -/
abbrev CubeSpace (S : Type) : Type :=
  {c : S → RectEmb k // IsDisjoint c}

theorem continuous_cube {S : Type} (s : S) : Continuous fun c : CubeSpace k S => c.1 s :=
  (continuous_apply s).comp continuous_subtype_val

variable (k) in
/-- The operad of little `k`-cubes. An operation with inputs `S` is a family of rectilinear
embeddings of the cube in itself, one for each element of `S`, with disjoint images. -/
def littleCubes : TopCat.OperadData where
  ops S _ := TopCat.of (CubeSpace k S)
  relabel e :=
    { toFun := fun c => ⟨fun t => c.1 (e.symm t), fun _ _ h => c.2 (e.symm.injective.ne h)⟩
      continuous_toFun := (continuous_pi fun t => continuous_cube (e.symm t)).subtype_mk _ }
  one := ⟨fun _ => RectEmb.id k, fun _ _ h => (h rfl).elim⟩
  comp φ c d := ⟨compCubes φ c.1 fun t => (d t).1, isDisjoint_compCubes c.2 fun t => (d t).2⟩
  continuous_comp φ := by
    refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
    exact RectEmb.continuous_comp.comp (((continuous_cube (φ s)).comp continuous_fst).prodMk
      ((continuous_cube (⟨s, rfl⟩ : {t // φ t = φ s})).comp
        ((continuous_apply (φ s)).comp continuous_snd)))
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  relabel_comp {_ _ _ _ _ _ _ _ φ φ'} e f h x y := Subtype.ext <| funext fun s =>
    compCubes_apply φ x.1 (fun t => (y t).1) (e.symm s)
      (f.eq_symm_apply.2 ((h _).symm.trans (congrArg φ' (e.apply_symm_apply s))))
  one_comp x := Subtype.ext <| funext fun s => RectEmb.id_comp (x.1 s)
  comp_one x := Subtype.ext <| funext fun s => RectEmb.comp_id (x.1 s)
  comp_assoc φ ψ z y x := Subtype.ext <| funext fun s => RectEmb.comp_assoc _ _ _

/-! ### The category of operators -/

open CubeFam

/-- The rectilinear embedding of a cube that is not sent to the base point. -/
def slotEmb {n : ℕ} : Slot k n → RectEmb k :=
  Sum.elim (fun _ => RectEmb.id k) fun s => s.2

theorem continuous_slotEmb {n : ℕ} : Continuous (slotEmb (k := k) (n := n)) :=
  continuous_const.sumElim (continuous_sigma fun _ => continuous_id)

theorem eq_inl_of_index {n : ℕ} {s : Slot k n} (h : s.index = none) : s = Sum.inl PUnit.unit := by
  rcases s with u | s
  · rfl
  · cases h

theorem eq_inr_of_index {n : ℕ} {s : Slot k n} {j : Fin n} (h : s.index = some j) :
    s = Sum.inr ⟨j, slotEmb s⟩ := by
  rcases s with u | ⟨j', c⟩
  · cases h
  · cases h
    rfl

variable {m n : ℕ}

/-- What an operator of the little cubes does to one cube, if its image under the map of pointed
sets is given. -/
def slot (x : (littleCubes k).Operators m n) (i : Fin m) :
    (o : Option (Fin n)) → x.1.hom.toFun (some i) = o → Slot k n
  | none, _ => Sum.inl PUnit.unit
  | some j, h => Sum.inr ⟨j, (x.2 ⟨some j, Option.some_ne_none j⟩).1 ⟨some i, h⟩⟩

theorem slot_eq (x : (littleCubes k).Operators m n) (i : Fin m) {o o' : Option (Fin n)}
    (h : x.1.hom.toFun (some i) = o) (h' : x.1.hom.toFun (some i) = o') :
    slot x i o h = slot x i o' h' := by
  subst h
  subst h'
  rfl

theorem index_slot (x : (littleCubes k).Operators m n) (i : Fin m) (o : Option (Fin n))
    (h : x.1.hom.toFun (some i) = o) : (slot x i o h).index = o := by
  cases o <;> rfl

/-- An operator of the little cubes as a morphism between families of cubes. -/
def toCubeHom (x : (littleCubes k).Operators m n) : CubeFam.Hom k m n :=
  ⟨fun i => slot x i _ rfl, fun i i' j c c' hii' h h' => by
    have e : x.1.hom.toFun (some i) = some j :=
      (index_slot x i _ rfl).symm.trans (congrArg Slot.index h)
    have e' : x.1.hom.toFun (some i') = some j :=
      (index_slot x i' _ rfl).symm.trans (congrArg Slot.index h')
    cases (slot_eq x i e rfl).trans h
    cases (slot_eq x i' e' rfl).trans h'
    exact (x.2 _).2 fun h => hii' (Option.some_injective _ (congrArg Subtype.val h))⟩

/-- A morphism between families of cubes as an operator of the little cubes, over a given map of
pointed sets. -/
def ofIndex (α : Fin m → Option (Fin n)) (g : {g : CubeFam.Hom k m n // g.index = α}) :
    (littleCubes k).Operators m n :=
  ⟨⟨⟨fun o => o.elim none α, rfl⟩⟩, fun j =>
    ⟨fun i => i.1.elim (RectEmb.id k) fun i => slotEmb (g.1.1 i), by
      obtain ⟨_ | j, hj⟩ := j
      · exact (hj rfl).elim
      obtain ⟨g, rfl⟩ := g
      rintro ⟨_ | i, hi⟩ ⟨_ | i', hi'⟩ h
      · cases hi
      · cases hi
      · cases hi'
      · exact g.2 i i' j _ _ (fun e => h (Subtype.ext (congrArg some e))) (eq_inr_of_index hi)
          (eq_inr_of_index hi')⟩⟩

/-- A morphism between families of cubes as an operator of the little cubes. -/
def ofCubeHom (g : CubeFam.Hom k m n) : (littleCubes k).Operators m n :=
  ofIndex g.index ⟨g, rfl⟩

theorem toCubeHom_ofCubeHom (g : CubeFam.Hom k m n) : toCubeHom (ofCubeHom g) = g := by
  refine Subtype.ext (funext fun i => ?_)
  rcases h : (g.1 i).index with _ | j
  · exact (slot_eq (ofCubeHom g) i rfl h).trans (eq_inl_of_index h).symm
  · exact (slot_eq (ofCubeHom g) i rfl h).trans (eq_inr_of_index h).symm

theorem toCubeHom_injective :
    Function.Injective (toCubeHom : (littleCubes k).Operators m n → CubeFam.Hom k m n) := by
  rintro ⟨f, c⟩ ⟨f', c'⟩ h
  have hs (i : Fin m) := congrFun (congrArg Subtype.val h) i
  obtain rfl : f = f' := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    rcases o with _ | i
    · exact f.hom.map_point.trans f'.hom.map_point.symm
    · exact (index_slot ⟨f, c⟩ i _ rfl).symm.trans
        ((congrArg Slot.index (hs i)).trans (index_slot ⟨f', c'⟩ i _ rfl))
  refine congrArg (Sigma.mk f) (funext fun j => Subtype.ext (funext fun i => ?_))
  obtain ⟨_ | j, hj⟩ := j
  · exact (hj rfl).elim
  obtain ⟨_ | i, hi⟩ := i
  · exact (hj (hi.symm.trans f.hom.map_point)).elim
  have h' := (slot_eq ⟨f, c⟩ i hi rfl).trans ((hs i).trans (slot_eq ⟨f, c'⟩ i rfl hi))
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2

theorem continuous_toCubeHom :
    Continuous (toCubeHom : (littleCubes k).Operators m n → CubeFam.Hom k m n) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_sigma fun f => ?_) _
  rcases h : f.hom.toFun (some i) with _ | j
  · exact continuous_const.congr fun c => slot_eq ⟨f, c⟩ i h rfl
  · refine Continuous.congr ?_ fun c => slot_eq ⟨f, c⟩ i h rfl
    exact continuous_inr.comp (continuous_sigmaMk.comp
      ((continuous_cube (⟨some i, h⟩ : {i // f.hom.toFun i = some j})).comp
        (continuous_apply (⟨some j, Option.some_ne_none j⟩ : {j : Option (Fin n) // j ≠ none}))))

theorem ofIndex_eq (g : CubeFam.Hom k m n) (α : Fin m → Option (Fin n)) (h : g.index = α) :
    ofIndex α ⟨g, h⟩ = ofCubeHom g := by
  subst h
  rfl

theorem isOpen_setOf_index (α : Fin m → Option (Fin n)) :
    IsOpen {g : CubeFam.Hom k m n | g.index = α} := by
  have h (o : Option (Fin n)) : IsOpen {s : Slot k n | s.index = o} := by
    refine isOpen_sum_iff.2 ⟨isOpen_discrete _, isOpen_sigma_iff.2 fun j => ?_⟩
    change IsOpen {_c : RectEmb k | some j = o}
    exact isOpen_const
  simp only [funext_iff, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (h (α i)).preimage
    (f := fun g : CubeFam.Hom k m n => g.1 i) ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_ofCubeHom :
    Continuous (ofCubeHom : CubeFam.Hom k m n → (littleCubes k).Operators m n) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ContinuousOn.continuousAt
    (continuousOn_iff_continuous_domRestrict.2 ?_) ((isOpen_setOf_index g₀.index).mem_nhds rfl)
  refine Continuous.congr ?_ fun g => ofIndex_eq g.1 g₀.index g.2
  refine continuous_sigmaMk.comp (continuous_pi fun j => Continuous.subtype_mk
    (continuous_pi fun i => ?_) _)
  rcases i.1 with _ | i
  · exact continuous_const
  · exact continuous_slotEmb.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_subtype_val))

/-- The operators of the little cubes are the morphisms between families of cubes, as spaces. -/
def operatorsHomeomorph (k m n : ℕ) : (littleCubes k).Operators m n ≃ₜ CubeFam.Hom k m n where
  toFun := toCubeHom
  invFun := ofCubeHom
  left_inv x := toCubeHom_injective (toCubeHom_ofCubeHom (toCubeHom x))
  right_inv := toCubeHom_ofCubeHom
  continuous_toFun := continuous_toCubeHom
  continuous_invFun := continuous_ofCubeHom

theorem toCubeHom_operatorId (n : ℕ) :
    toCubeHom ((littleCubes k).operatorId n) = CubeFam.Hom.id k n :=
  rfl

theorem toCubeHom_operatorComp {l m n : ℕ} (x : (littleCubes k).Operators l m)
    (y : (littleCubes k).Operators m n) :
    toCubeHom ((littleCubes k).operatorComp x y) = (toCubeHom x).comp (toCubeHom y) := by
  refine Subtype.ext (funext fun i => ?_)
  change slot _ i _ rfl = Slot.comp (toCubeHom y).1 (slot x i _ rfl)
  obtain ⟨_ | j, h⟩ : ∃ o, x.1.hom.toFun (some i) = o := ⟨_, rfl⟩
  · have h' : ((littleCubes k).operatorComp x y).1.hom.toFun (some i) = none :=
      (congrArg y.1.hom.toFun h).trans y.1.hom.map_point
    rw [slot_eq _ i rfl h', slot_eq x i rfl h]
    rfl
  obtain ⟨_ | l, h₂⟩ : ∃ o, y.1.hom.toFun (some j) = o := ⟨_, rfl⟩
  · have h' : ((littleCubes k).operatorComp x y).1.hom.toFun (some i) = none :=
      (congrArg y.1.hom.toFun h).trans h₂
    rw [slot_eq _ i rfl h', slot_eq x i rfl h]
    exact (Slot.comp_inr_inl _ j _ (slot_eq y j rfl h₂)).symm
  · have h' : ((littleCubes k).operatorComp x y).1.hom.toFun (some i) = some l :=
      (congrArg y.1.hom.toFun h).trans h₂
    rw [slot_eq _ i rfl h', slot_eq x i rfl h]
    refine Eq.trans ?_ (Slot.comp_inr_inr _ j _ (slot_eq y j rfl h₂)).symm
    refine congrArg Sum.inr (congrArg (Sigma.mk l) ?_)
    exact compCubes_apply (fun i : {i // (x.1 ≫ y.1).hom.toFun i = some l} =>
      (⟨x.1.hom.toFun i.1, i.2⟩ : {j // y.1.hom.toFun j = some l}))
        (y.2 ⟨some l, Option.some_ne_none l⟩).1
        (fun j i => (x.2 ⟨j.1, fun e => Option.some_ne_none l
          (j.2.symm.trans ((congrArg y.1.hom.toFun e).trans y.1.hom.map_point))⟩).1
            ⟨i.1.1, congrArg Subtype.val i.2⟩) ⟨some i, h'⟩ (t := ⟨some j, h₂⟩) (Subtype.ext h)

end ComplementaryLemmas.FiniteSetOperad
