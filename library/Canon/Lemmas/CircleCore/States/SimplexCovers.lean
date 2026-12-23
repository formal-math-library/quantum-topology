/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.SimplexFamilies

/-!
# Maps that depend on the points of several contractible spaces

Let maps of simplicial spaces depend on the points of some sets, with simplices as in
`SimplexFamily`, so that they agree where the sets overlap. If any three of the sets have a point in
common, then the values of all these maps at an object are isomorphic, and these isomorphisms
compose.

## Main definitions and results

* `AdditionalLemmas.CircleCore.SimplexCover`
* `AdditionalLemmas.CircleCore.SimplexCover.iso`, `AdditionalLemmas.CircleCore.SimplexCover.iso_trans`
* `AdditionalLemmas.CircleCore.SimplexCover.iso_natural`, `AdditionalLemmas.CircleCore.SimplexCover.map_iso`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {W W' Y Y' : NUpleSimplicialSpace.{0} 1} {C C' : Type*}

theorem pathHom_congr {γ γ' : Δ[1] ⟶ Y.obj (op (zeroIndex 1))} (h : γ = γ') {y y' : Y.Obj}
    (h₀ : intervalVertex 0 ≫ γ = SSet.const y) (h₁ : intervalVertex 1 ≫ γ = SSet.const y') :
    pathHom (X := Y) γ h₀ h₁ = pathHom γ' (h ▸ h₀) (h ▸ h₁) := by
  subst h
  rfl

namespace SimplexFamily

variable (F : SimplexFamily C W Y) {c c' c'' : C} {w : W.Obj} {y y' y'' : Y.Obj}

variable (c c' w) in
/-- The path between the values of two points at an object. -/
def pathAt : Δ[1] ⟶ Y.obj (op (zeroIndex 1)) :=
  lift (𝟙 _) (SSet.const w) ≫ (F.map ![c, c']).app (op (zeroIndex 1))

theorem vertex_comp_pathAt (i : Fin 2) (h : objMap (F.obj (![c, c'] i)) w = y) :
    intervalVertex i ≫ F.pathAt c c' w = SSet.const y :=
  (congrArg (intervalVertex i ≫ ·) (F.pathOf_path c c' w).symm).trans
    ((vertex_comp_pathOf_objMap (F.path_ev c c' i) w).trans (congrArg SSet.const h))

/-- **The values of two points at an object are isomorphic.** -/
def isoAt (h : objMap (F.obj c) w = y) (h' : objMap (F.obj c') w = y') : hoCat.mk y ≅ hoCat.mk y' :=
  @asIso _ _ _ _ (pathHom (X := Y) (F.pathAt c c' w) (F.vertex_comp_pathAt 0 h)
    (F.vertex_comp_pathAt 1 h')) (isIso_pathHom _ _ _)

/-- The isomorphisms of functors at an object. -/
theorem isoAt_rfl : F.isoAt (c := c) (c' := c') (w := w) rfl rfl =
    (F.iso c c').app (hoCat.mk w) :=
  Iso.ext (pathHom_congr (F.pathOf_path c c' w).symm (F.vertex_comp_pathAt 0 rfl)
    (F.vertex_comp_pathAt 1 rfl))

theorem isoAt_trans (h : objMap (F.obj c) w = y) (h' : objMap (F.obj c') w = y')
    (h'' : objMap (F.obj c'') w = y'') : F.isoAt h h' ≪≫ F.isoAt h' h'' = F.isoAt h h'' := by
  subst h h' h''
  rw [isoAt_rfl, isoAt_rfl, isoAt_rfl]
  exact congrArg (fun t => t.app (hoCat.mk w)) (F.iso_trans c c' c'')

theorem isoAt_self (h : objMap (F.obj c) w = y) : F.isoAt h h = Iso.refl _ :=
  Iso.ext ((cancel_epi (F.isoAt h h).hom).1
    ((congrArg Iso.hom (F.isoAt_trans h h h)).trans (Category.comp_id _).symm))

/-- The isomorphisms are natural. -/
theorem isoAt_natural {a a' : W ⟶ Y} (h : F.obj c = a) (h' : F.obj c' = a') {w' : W.Obj}
    (φ : hoCat.mk w ⟶ hoCat.mk w') :
    (hoCat.map a).map φ ≫ (F.isoAt (congrArg (fun t => objMap t w') h)
        (congrArg (fun t => objMap t w') h')).hom =
      (F.isoAt (congrArg (fun t => objMap t w) h) (congrArg (fun t => objMap t w) h')).hom ≫
        (hoCat.map a').map φ := by
  subst h h'
  rw [isoAt_rfl, isoAt_rfl]
  exact (F.iso c c').hom.naturality φ

/-- Maps `g` and `k` carry the maps of one family to those of another one. -/
structure IsMap (F : SimplexFamily C W Y) (F' : SimplexFamily C' W' Y') (g : Y ⟶ Y') (k : W ⟶ W')
    (ψ : C → C') : Prop where
  map_comp {l : ℕ} (u : Fin (l + 1) → C) :
    F.map u ≫ g = Functor.whiskerRight k (tensorLeft _) ≫ F'.map (ψ ∘ u)

variable {F} {F' : SimplexFamily C' W' Y'} {g : Y ⟶ Y'} {k : W ⟶ W'} {ψ : C → C'}
  (hF : F.IsMap F' g k ψ)

include hF

theorem IsMap.obj (c : C) : F.obj c ≫ g = k ≫ F'.obj (ψ c) := by
  ext K : 2
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t.app K)
    (hF.map_comp fun _ : Fin 1 => c)).trans ((Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]

theorem IsMap.objMap_eq {c : C} (h : objMap (F.obj c) w = y) :
    objMap (F'.obj (ψ c)) (objMap k w) = objMap g y := by
  subst h
  exact congrArg (fun t => objMap t w) (hF.obj c).symm

/-- Maps of families preserve the isomorphisms. -/
theorem IsMap.isoAt (h : objMap (F.obj c) w = y) (h' : objMap (F.obj c') w = y') :
    (hoCat.map g).mapIso (F.isoAt h h') = F'.isoAt (hF.objMap_eq h) (hF.objMap_eq h') := by
  have h₁ : F.pathAt c c' w ≫ g.app _ = F'.pathAt (ψ c) (ψ c') (objMap k w) := by
    have h₂ := congrArg (fun t => lift (𝟙 _) (SSet.const w) ≫ t.app (op (zeroIndex 1)))
      (hF.map_comp ![c, c'])
    rw [show ψ ∘ ![c, c'] = ![ψ c, ψ c'] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at h₂
    refine (Category.assoc _ _ _).trans (h₂.trans ((Category.assoc _ _ _).symm.trans ?_))
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp only [Functor.whiskerRight_app, curriedTensor_obj_map, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, lift_snd]
      exact SSet.const_comp _ _
  have h₂ (i : Fin 2) {z : Y.Obj} (hz : intervalVertex i ≫ F.pathAt c c' w = SSet.const z) :
      intervalVertex i ≫ F.pathAt c c' w ≫ g.app _ = SSet.const (objMap g z) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (SSet.const_comp _ _))
  exact Iso.ext ((map_pathHom g _ (F.vertex_comp_pathAt 0 h) (F.vertex_comp_pathAt 1 h')
    (h₂ 0 (F.vertex_comp_pathAt 0 h)) (h₂ 1 (F.vertex_comp_pathAt 1 h'))).trans
      (pathHom_congr h₁ _ _))

end SimplexFamily

/-- **Sets of points with simplices of maps** from `W` to `Y`, which agree where the sets overlap.
-/
structure SimplexCover (I V : Type*) (W Y : NUpleSimplicialSpace.{0} 1) where
  /-- The sets. -/
  carrier : I → Set V
  /-- The maps. -/
  family (i : I) : SimplexFamily (carrier i) W Y
  agree {i j : I} {l : ℕ} (u : Fin (l + 1) → carrier i) (v : Fin (l + 1) → carrier j)
    (h : ∀ r, (u r : V) = v r) : (family i).map u = (family j).map v
  exists_mem (i j k : I) : ∃ v, v ∈ carrier i ∧ v ∈ carrier j ∧ v ∈ carrier k

namespace SimplexCover

variable {I V I' V' : Type*} {S : SimplexCover I V W Y} {i j k : I} {c c' : S.carrier i}
  {d d' : S.carrier j} {e : S.carrier k} {w : W.Obj} {y y' y'' : Y.Obj}

theorem obj_eq (h : (c : V) = d) : (S.family i).obj c = (S.family j).obj d := by
  have h' := S.agree (fun _ : Fin 1 => c) (fun _ => d) fun _ => h
  exact NatTrans.ext (funext fun K => congrArg (fun t => _ ≫ t.app K) h')

theorem objMap_eq (h : (c : V) = d) (h' : objMap ((S.family i).obj c) w = y) :
    objMap ((S.family j).obj d) w = y :=
  (congrArg (fun t => objMap t w) (obj_eq h)).symm.trans h'

/-- Two of the sets give the same isomorphisms between common points. -/
theorem isoAt_eq (h : (c : V) = d) (h' : (c' : V) = d') (g : objMap ((S.family i).obj c) w = y)
    (g' : objMap ((S.family i).obj c') w = y') :
    (S.family i).isoAt g g' = (S.family j).isoAt (objMap_eq h g) (objMap_eq h' g') := by
  have h₁ := S.agree ![c, c'] ![d, d'] (Fin.forall_fin_two.2 ⟨h, h'⟩)
  have h₂ : (S.family i).pathAt c c' w = (S.family j).pathAt d d' w :=
    congrArg (fun t => lift (𝟙 _) (SSet.const w) ≫ t.app (op (zeroIndex 1))) h₁
  exact Iso.ext (pathHom_congr h₂ ((S.family i).vertex_comp_pathAt 0 g)
    ((S.family i).vertex_comp_pathAt 1 g'))

/-- **The values at an object are isomorphic.** -/
def iso (h : objMap ((S.family i).obj c) w = y) (h' : objMap ((S.family j).obj d) w = y') :
    hoCat.mk y ≅ hoCat.mk y' :=
  have h₁ := (S.exists_mem i j j).choose_spec
  (S.family i).isoAt (c' := ⟨_, h₁.1⟩) h rfl ≪≫
    (S.family j).isoAt (c := ⟨_, h₁.2.1⟩) (objMap_eq (i := i) (c := ⟨_, h₁.1⟩) rfl rfl) h'

/-- The isomorphism may be taken along any common point. -/
theorem iso_eq (h : objMap ((S.family i).obj c) w = y) (h' : objMap ((S.family j).obj d) w = y')
    (hc : (c' : V) = d') {z : Y.Obj} (g : objMap ((S.family i).obj c') w = z) :
    iso h h' = (S.family i).isoAt h g ≪≫ (S.family j).isoAt (objMap_eq hc g) h' := by
  have h₁ := (S.exists_mem i j j).choose_spec
  have h₂ := isoAt_eq (i := i) (j := j) (c := ⟨_, h₁.1⟩) (d := ⟨_, h₁.2.1⟩) (w := w) rfl hc rfl g
  refine (congrArg (_ ≪≫ ·) ((S.family j).isoAt_trans _ (objMap_eq hc g) h').symm).trans ?_
  rw [← h₂, ← Iso.trans_assoc, (S.family i).isoAt_trans]

/-- **The isomorphisms compose.** -/
theorem iso_trans (h : objMap ((S.family i).obj c) w = y)
    (h' : objMap ((S.family j).obj d) w = y') (h'' : objMap ((S.family k).obj e) w = y'') :
    iso h h' ≪≫ iso h' h'' = iso h h'' := by
  obtain ⟨v, h₁, h₂, h₃⟩ := S.exists_mem i j k
  let z := objMap ((S.family i).obj ⟨v, h₁⟩) w
  have g : objMap ((S.family j).obj ⟨v, h₂⟩) w = z := objMap_eq (i := i) (c := ⟨v, h₁⟩) rfl rfl
  rw [iso_eq h h' (c' := ⟨v, h₁⟩) (d' := ⟨v, h₂⟩) rfl rfl,
    iso_eq h' h'' (c' := ⟨v, h₂⟩) (d' := ⟨v, h₃⟩) rfl g,
    iso_eq h h'' (c' := ⟨v, h₁⟩) (d' := ⟨v, h₃⟩) rfl rfl, Iso.trans_assoc]
  refine congrArg (_ ≪≫ ·) ?_
  rw [← Iso.trans_assoc, (S.family j).isoAt_trans, (S.family j).isoAt_self]
  exact Iso.refl_trans _

/-- Within one set they are the straight ones. -/
theorem iso_same (h : objMap ((S.family i).obj c) w = y)
    (h' : objMap ((S.family i).obj c') w = y') : iso h h' = (S.family i).isoAt h h' :=
  (iso_eq h h' (c' := c) (d' := c) rfl h).trans ((S.family i).isoAt_trans h h h')

/-- At common points of the sets they are trivial. -/
theorem iso_of_eq (hc : (c : V) = d) (h : objMap ((S.family i).obj c) w = y)
    (h' : objMap ((S.family j).obj d) w = y) : iso h h' = Iso.refl _ := by
  rw [iso_eq h h' hc h, (S.family i).isoAt_self, (S.family j).isoAt_self]
  exact Iso.refl_trans _

/-- **The isomorphisms are natural.** -/
theorem iso_natural {a a' : W ⟶ Y} (h : (S.family i).obj c = a) (h' : (S.family j).obj d = a')
    {w' : W.Obj} (φ : hoCat.mk w ⟶ hoCat.mk w') :
    (hoCat.map a).map φ ≫ (iso (congrArg (fun t => objMap t w') h)
        (congrArg (fun t => objMap t w') h')).hom =
      (iso (congrArg (fun t => objMap t w) h) (congrArg (fun t => objMap t w) h')).hom ≫
        (hoCat.map a').map φ := by
  obtain ⟨v, h₁, h₂, -⟩ := S.exists_mem i j j
  have g : (S.family j).obj ⟨v, h₂⟩ = (S.family i).obj ⟨v, h₁⟩ := obj_eq rfl
  rw [iso_eq _ _ (c' := ⟨v, h₁⟩) (d' := ⟨v, h₂⟩) rfl rfl,
    iso_eq _ _ (c' := ⟨v, h₁⟩) (d' := ⟨v, h₂⟩) rfl rfl]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((S.family i).isoAt_natural h rfl φ)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((S.family j).isoAt_natural g h' φ)).trans (Category.assoc _ _ _).symm)

variable {S' : SimplexCover I' V' W' Y'} {g : Y ⟶ Y'} {k₀ : W ⟶ W'} {t : I → I'}
  {ψ : ∀ i, S.carrier i → S'.carrier (t i)}

/-- **Maps of the points preserve the isomorphisms.** -/
theorem map_iso (hψ : ∀ i, (S.family i).IsMap (S'.family (t i)) g k₀ (ψ i))
    (hψ' : ∀ {i j} (c : S.carrier i) (d : S.carrier j), (c : V) = d → (ψ i c : V') = ψ j d)
    (h : objMap ((S.family i).obj c) w = y) (h' : objMap ((S.family j).obj d) w = y') :
    (hoCat.map g).mapIso (iso h h') = iso ((hψ i).objMap_eq h) ((hψ j).objMap_eq h') := by
  obtain ⟨v, h₁, h₂, -⟩ := S.exists_mem i j j
  rw [iso_eq h h' (c' := ⟨v, h₁⟩) (d' := ⟨v, h₂⟩) rfl rfl,
    iso_eq _ _ (hψ' ⟨v, h₁⟩ ⟨v, h₂⟩ rfl) ((hψ i).objMap_eq rfl), Functor.mapIso_trans,
    (hψ i).isoAt, (hψ j).isoAt]
  rfl

end SimplexCover

end AdditionalLemmas.CircleCore

end
