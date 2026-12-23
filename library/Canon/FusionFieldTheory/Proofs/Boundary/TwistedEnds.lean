/-
The two ends of paths between the paths of two families differ by translations.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.FamilyDescent
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedLabels
import Canon.FusionFieldTheory.Proofs.Extension.ArrowClasses

/-!
# The ends of paths of families

Let a space of families map to a space of paths with two evaluations to the values which agree on
it, let constant families be a section, and let the start of paths be an equivalence on arrows.
The path of a family is equivalent to the constant one at its value, starting at the identity, so
the end on arrows between the paths of two families is the start followed by composition on both
sides with the invertible ends of these equivalences. So the symmetry of cells commuting with
translations gives it for cells of paths with equal ends. In a category equivalent to a linear
one exactly one morphism is fixed by the automorphisms of its ends, the zero one.

## Main results

* `FusionFieldTheory.Boundary.exists_translations`: **the ends differ by translations.**
* `FusionFieldTheory.Boundary.twistedSymm_ends`: the symmetry at the ends.
* `FusionFieldTheory.Boundary.existsUnique_fixed_of_equivalence`: the fixed morphism.
-/

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Simplicial Opposite TensorCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage homImageComp homImageId)

noncomputable section

namespace FusionFieldTheory.Boundary

universe w₁ v₁ u₁ w₂ v₂ u₂ u

section Functors

/-- The symmetry passes to a full and faithful functor and one isomorphic to it followed by a
functor with the symmetry to the identity. -/
theorem TwistedSymm.of_iso {H K : Type*} [Category H] [Category K] {G G' : H ⥤ K} [G.Full]
    [G.Faithful] {S : K ⥤ K} (φ : G' ≅ G ⋙ S) (h : TwistedSymm S (𝟭 K)) : TwistedSymm G G' := by
  intro P Q μ ν ⟨θ, θ', hne, e, e'⟩
  let α : ∀ {X : H}, (G.obj X ≅ G'.obj X) → (S.obj (G.obj X) ≅ G.obj X) :=
    fun {X} i => (φ.app X).symm ≪≫ i.symm
  have key : ∀ {X Y : H} (i : G.obj X ≅ G'.obj X) (j : G.obj Y ≅ G'.obj Y) (t : X ⟶ Y),
      G.map t ≫ j.hom = i.hom ≫ G'.map t ↔
        S.map (G.map t) ≫ (α j).hom = (α i).hom ≫ (𝟭 K).map (G.map t) := fun i j t => by
    have n : G'.map t ≫ φ.hom.app _ = φ.hom.app _ ≫ S.map (G.map t) := φ.hom.naturality t
    simp only [α, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.id_map, Category.assoc]
    rw [← cancel_epi (φ.hom.app _), ← reassoc_of% n, Iso.hom_inv_id_app_assoc,
      Iso.hom_inv_id_app_assoc, ← cancel_epi i.hom, ← cancel_mono j.hom]
    simp [eq_comm]
  obtain ⟨η, η', hne', f, f'⟩ := h (α μ) (α ν)
    ⟨_, _, G.map_injective.ne hne, (key μ ν θ).1 e, (key μ ν θ').1 e'⟩
  obtain ⟨η, rfl⟩ := G.map_surjective η
  obtain ⟨η', rfl⟩ := G.map_surjective η'
  exact ⟨η, η', fun c => hne' (congrArg _ c), (key ν μ η).2 f, (key ν μ η').2 f'⟩

end Functors

section Pseudofunctor

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  (F : Pseudofunctor L B) {a a' b b' : L} {a₀ a₀' b₀ b₀' : B} (ha : F.obj a = a₀)
  (ha' : F.obj a' = a₀') (hb : F.obj b = b₀) (hb' : F.obj b' = b₀')

/-- Named images commute with composition on both sides. -/
def homImageConjIso (p : a' ⟶ a) (q : b ⟶ b') :
    homImage F ha hb ⋙ postcomp a₀ ((homImage F hb hb').obj q) ⋙
        precomp b₀' ((homImage F ha' ha).obj p) ≅
      (postcomp a q ⋙ precomp b' p) ⋙ homImage F ha' hb' := by
  subst ha ha' hb hb'
  exact NatIso.ofComponents
    (fun f => whiskerLeftIso (F.map p) (F.mapComp f q).symm ≪≫ (F.mapComp p (f ≫ q)).symm)
    fun {f g} θ => by
      change F.map p ◁ (F.map₂ θ ▷ F.map q) ≫ F.map p ◁ (F.mapComp g q).inv ≫
          (F.mapComp p (g ≫ q)).inv =
        (F.map p ◁ (F.mapComp f q).inv ≫ (F.mapComp p (f ≫ q)).inv) ≫ F.map₂ (p ◁ θ ▷ q)
      simp [F.map₂_whisker_left, F.map₂_whisker_right]

/-- Two objects over one, with the images on 1-morphisms equivalences, are joined by 1-morphisms
over the identity inverse to each other. -/
theorem exists_inverse_over {c : B} (hac : F.obj a = c) (hbc : F.obj b = c)
    [(homImage F hac hbc).IsEquivalence] [(homImage F hbc hac).IsEquivalence]
    [(homImage F hac hac).IsEquivalence] [(homImage F hbc hbc).IsEquivalence] :
    ∃ (p : a ⟶ b) (p' : b ⟶ a), Nonempty (p ≫ p' ≅ 𝟙 a) ∧ Nonempty (p' ≫ p ≅ 𝟙 b) ∧
      Nonempty ((homImage F hac hbc).obj p ≅ 𝟙 c) ∧
        Nonempty ((homImage F hbc hac).obj p' ≅ 𝟙 c) := by
  obtain ⟨p, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := homImage F hac hbc) (𝟙 c)
  obtain ⟨p', ⟨i'⟩⟩ := Functor.EssSurj.mem_essImage (F := homImage F hbc hac) (𝟙 c)
  exact ⟨p, p',
    ⟨(homImage F hac hac).preimageIso (homImageComp F hac hbc hac p p' ≪≫ whiskerRightIso i _ ≪≫
      λ_ _ ≪≫ i' ≪≫ (homImageId F hac).symm)⟩,
    ⟨(homImage F hbc hbc).preimageIso (homImageComp F hbc hac hbc p' p ≪≫ whiskerRightIso i' _ ≪≫
      λ_ _ ≪≫ i ≪≫ (homImageId F hbc).symm)⟩, ⟨i⟩, ⟨i'⟩⟩

/-- Named images of invertible 1-morphisms are invertible. -/
theorem isInvertible_homImage {p : a ⟶ b} {p' : b ⟶ a} (e : p ≫ p' ≅ 𝟙 a) (e' : p' ≫ p ≅ 𝟙 b) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible ((homImage F ha hb).obj p) :=
  ⟨(homImage F hb ha).obj p',
    ⟨(homImageId F ha).symm ≪≫ (homImage F ha ha).mapIso e.symm ≪≫ homImageComp F ha hb ha p p'⟩,
    ⟨(homImageComp F hb ha hb p' p).symm ≪≫ (homImage F hb hb).mapIso e' ≪≫ homImageId F hb⟩⟩

end Pseudofunctor

section MarkMap

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}

/-- Named images along a composite are named images of named images. -/
def homImageTransIso (F : MarkMap h h') (G : MarkMap h' h'') {H : MarkMap h h''}
    (e : MarkMapComposition.comp F G = H) {a b : MarkedBicat h} {a₁ b₁ : MarkedBicat h'}
    {a₀ b₀ : MarkedBicat h''} (ha₁ : F.pseudofunctor.obj a = a₁)
    (hb₁ : F.pseudofunctor.obj b = b₁) (ha : G.pseudofunctor.obj a₁ = a₀)
    (hb : G.pseudofunctor.obj b₁ = b₀) (ha' : H.pseudofunctor.obj a = a₀)
    (hb' : H.pseudofunctor.obj b = b₀) :
    homImage F.pseudofunctor ha₁ hb₁ ⋙ homImage G.pseudofunctor ha hb ≅
      homImage H.pseudofunctor ha' hb' := by
  subst e ha₁ hb₁ ha hb
  exact NatIso.ofComponents (fun f => eqToIso (MarkedArr.ext' rfl)) fun {f g} α => by
    change G.pseudofunctor.map₂ (F.pseudofunctor.map₂ α) ≫ 𝟙 _ =
      𝟙 _ ≫ (MarkMapComposition.comp F G).pseudofunctor.map₂ α
    rw [Category.id_comp, Category.comp_id]
    exact MarkMapComposition.cell_cell_comp F G α

end MarkMap

section Families

variable {n : ℕ} {XK XI X : NUpleSimplicialSpace.{u} (n + 2)} (hXI : IsCompleteNFoldSegal XI)
  (hX : IsCompleteNFoldSegal X) (τ : X ⟶ XK) (r : XK ⟶ XI) (E : Fin 2 → (XI ⟶ X)) (B : XK ⟶ X)
  (hB : ∀ i, r ≫ E i = B) (hτ : τ ≫ B = 𝟙 X)
  [∀ (x y : XI.Obj) (x' y' : X.Obj) (hx : objMap (E 0) x = x') (hy : objMap (E 0) y = y'),
    (hoCat.map (homSpaceMapOfEq (E 0) hx hy)).IsEquivalence]

/-- The functor of an end on arrows of paths between constant objects. -/
abbrev endHom (i : Fin 2) (c c' : X.Obj) :=
  cellsHom hXI hX (E i) (objMap_constPath τ r E B hB hτ i c)
    (objMap_constPath τ r E B hB hτ i c')

/-- The start is an equivalence on arrows of paths between constant objects. -/
theorem isEquivalence_endHom_zero (c c' : X.Obj) :
    (endHom hXI hX τ r E B hB hτ 0 c c').IsEquivalence :=
  isEquivalence_homImage_cells hXI hX (E 0) _ _

include hB hτ in
/-- Between constant paths the two ends agree. -/
theorem nonempty_endHom_iso (c c' : X.Obj) :
    Nonempty (endHom hXI hX τ r E B hB hτ 0 c c' ≅ endHom hXI hX τ r E B hB hτ 1 c c') := by
  let Φ := cellsHom hX hXI (τ ≫ r) (x := c) (y := c') rfl rfl
  let K := cellsHom hX hX (𝟙 X) (x := c) (y := c') (x' := c) (y' := c') rfl rfl
  have : (hoCat.map (homSpaceMapOfEq (𝟙 X) (x := c) (y := c') (x' := c) (y' := c') rfl
      rfl)).IsEquivalence := by
    refine cast (congrArg (fun F => (hoCat.map F).IsEquivalence)
      (homSpaceMapOfEq_id c c' rfl rfl)).symm ?_
    rw [hoCat.map_id]
    infer_instance
  have : K.IsEquivalence := isEquivalence_homImage_cells hX hX (𝟙 X) _ _
  have hi : ∀ i, Nonempty (Φ ⋙ endHom hXI hX τ r E B hB hτ i c c' ≅ K) := fun i =>
    ⟨homImageTransIso _ _ ((comp_cellsMarkMap hX hXI hX (τ ≫ r) (E i)).trans
      (congrArg (cellsMarkMap hX hX) ((Category.assoc _ _ _).trans
        ((congrArg (τ ≫ ·) (hB i)).trans hτ)))) _ _ _ _ _ _⟩
  obtain ⟨e₀⟩ := hi 0
  obtain ⟨e₁⟩ := hi 1
  have := isEquivalence_endHom_zero hXI hX τ r E B hB hτ c c'
  have : (Φ ⋙ endHom hXI hX τ r E B hB hτ 0 c c').IsEquivalence :=
    Functor.isEquivalence_of_iso e₀.symm
  have : Φ.IsEquivalence :=
    Functor.isEquivalence_of_comp_right Φ (endHom hXI hX τ r E B hB hτ 0 c c')
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight Φ.asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (e₀ ≪≫ e₁.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Φ.asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _⟩

/-- The functor of an end on arrows between the paths of two families. -/
abbrev pathEnd (i : Fin 2) (b b' : XK.Obj) :=
  cellsHom hXI hX (E i) (objMap_restrict r E B hB i b) (objMap_restrict r E B hB i b')

include hB hτ in
/-- **The ends differ by translations**: the end is the start followed by composition on both
sides with invertible loops at the values. -/
theorem exists_translations (b b' : XK.Obj) :
    ∃ (t : pt hX (objMap B b) ⟶ pt hX (objMap B b))
      (t' : pt hX (objMap B b') ⟶ pt hX (objMap B b')),
      CobordismLow.DimensionTwo.DualPart.IsInvertible t ∧
      CobordismLow.DimensionTwo.DualPart.IsInvertible t' ∧
      Nonempty (pathEnd hXI hX r E B hB 1 b b' ≅
        pathEnd hXI hX r E B hB 0 b b' ⋙ postcomp _ t' ⋙ precomp _ t) := by
  let F := fun i => (cellsMarkMap hXI hX (E i)).pseudofunctor
  let oc := fun i z => obj_cellsMarkMap hXI hX (E i) (objMap_constPath τ r E B hB hτ i z)
  let ob := fun i z => obj_cellsMarkMap hXI hX (E i) (objMap_restrict r E B hB i z)
  have hE : ∀ x y (z : X.Obj) (hx : objMap (E 0) x = z) (hy : objMap (E 0) y = z),
      (cellsHom hXI hX (E 0) hx hy).IsEquivalence := fun _ _ _ hx hy =>
    isEquivalence_homImage_cells hXI hX (E 0) hx hy
  have hc := objMap_constPath τ r E B hB hτ 0
  have hb := objMap_restrict r E B hB 0
  have hinv : ∀ z, ∃ (p : pt hXI (objMap (τ ≫ r) (objMap B z)) ⟶ pt hXI (objMap r z))
      (p' : pt hXI (objMap r z) ⟶ pt hXI (objMap (τ ≫ r) (objMap B z))),
      Nonempty (p ≫ p' ≅ 𝟙 _) ∧ Nonempty (p' ≫ p ≅ 𝟙 _) ∧
        Nonempty ((homImage (F 0) (oc 0 (objMap B z)) (ob 0 z)).obj p ≅ 𝟙 _) ∧
          Nonempty ((homImage (F 0) (ob 0 z) (oc 0 (objMap B z))).obj p' ≅ 𝟙 _) := fun z =>
    have := hE _ _ _ (hc (objMap B z)) (hb z)
    have := hE _ _ _ (hb z) (hc (objMap B z))
    have := hE _ _ _ (hc (objMap B z)) (hc (objMap B z))
    have := hE _ _ _ (hb z) (hb z)
    exists_inverse_over (F 0) (oc 0 (objMap B z)) (ob 0 z)
  obtain ⟨p, p', ⟨e⟩, ⟨e'⟩, -, ⟨i'⟩⟩ := hinv b
  obtain ⟨q, q', ⟨d⟩, ⟨d'⟩, ⟨j⟩, -⟩ := hinv b'
  obtain ⟨ψ⟩ := nonempty_endHom_iso hXI hX τ r E B hB hτ (objMap B b) (objMap B b')
  refine ⟨(homImage (F 1) (ob 1 b) (oc 1 _)).obj p', (homImage (F 1) (oc 1 _) (ob 1 b')).obj q,
    isInvertible_homImage _ _ _ e' e, isInvertible_homImage _ _ _ d d', ?_⟩
  let W := postcomp (pt hXI (objMap (τ ≫ r) (objMap B b))) q ⋙
    precomp (pt hXI (objMap r b')) p'
  let S := fun i => postcomp (pt hX (objMap B b)) ((homImage (F i) (oc i _) (ob i b')).obj q) ⋙
    precomp (pt hX (objMap B b')) ((homImage (F i) (ob i b) (oc i _)).obj p')
  have hnat : ∀ i, Nonempty (endHom hXI hX τ r E B hB hτ i (objMap B b) (objMap B b') ⋙ S i ≅
      W ⋙ pathEnd hXI hX r E B hB i b b') := fun i =>
    ⟨homImageConjIso (F i) (oc i _) (ob i b) (oc i _) (ob i b') p' q⟩
  have : W.IsEquivalence :=
    have : (postcomp (pt hXI (objMap (τ ≫ r) (objMap B b))) q).IsEquivalence :=
      (postcompEquivalenceOfIso d.symm d' _).isEquivalence_functor
    have : (precomp (pt hXI (objMap r b')) p').IsEquivalence :=
      (precompEquivalenceOfIso e'.symm e _).isEquivalence_functor
    Functor.isEquivalence_trans _ _
  obtain ⟨n₀⟩ := hnat 0
  obtain ⟨n₁⟩ := hnat 1
  let u : S 0 ≅ 𝟭 _ :=
    Functor.isoWhiskerRight ((postcomposing _ _ _).mapIso j ≪≫ rightUnitorNatIso _ _) _ ≪≫
      Functor.leftUnitor _ ≪≫ (precomposing _ _ _).mapIso i' ≪≫ leftUnitorNatIso _ _
  let key : W ⋙ pathEnd hXI hX r E B hB 1 b b' ≅ W ⋙ pathEnd hXI hX r E B hB 0 b b' ⋙ S 1 :=
    n₁.symm ≪≫ Functor.isoWhiskerRight (ψ.symm ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ u.symm ≪≫ n₀) _ ≪≫ Functor.associator _ _ _
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight W.asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ key ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight W.asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _⟩

include hB hτ in
/-- **The symmetry at the ends.** If cells commuting with translations of two values go both ways,
so do cells of paths with equal ends. -/
theorem twistedSymm_ends (b b' : XK.Obj)
    (hsym : ∀ (t : pt hX (objMap B b) ⟶ pt hX (objMap B b))
      (t' : pt hX (objMap B b') ⟶ pt hX (objMap B b')),
      CobordismLow.DimensionTwo.DualPart.IsInvertible t →
      CobordismLow.DimensionTwo.DualPart.IsInvertible t' →
      TwistedSymm (postcomp (pt hX (objMap B b)) t' ⋙ precomp (pt hX (objMap B b')) t) (𝟭 _)) :
    TwistedSymm (pathEnd hXI hX r E B hB 0 b b') (pathEnd hXI hX r E B hB 1 b b') := by
  obtain ⟨t, t', ht, ht', ⟨φ⟩⟩ := exists_translations hXI hX τ r E B hB hτ b b'
  have : (pathEnd hXI hX r E B hB 0 b b').IsEquivalence :=
    isEquivalence_homImage_cells hXI hX (E 0) _ _
  intro P Q μ ν h
  exact TwistedSymm.of_iso φ (hsym t t' ht ht') μ ν h

end Families

section Fixed

variable {k : Type} [Field k] [CharZero k]

include k in
/-- In a category equivalent to a linear one in characteristic zero exactly one morphism is fixed
by the automorphisms of its ends. -/
theorem existsUnique_fixed_of_equivalence {C H : Type*} [Category C] [Preadditive C] [Linear k C]
    [Category H] (T : C ⥤ H) [T.IsEquivalence] (P Q : H) :
    ∃! z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z := by
  obtain ⟨z, hz⟩ := FusionFieldTheory.Extension.exists_forall_conj_eq T P Q
  refine ⟨z, hz, fun y hy => ?_⟩
  let p := T.objObjPreimageIso P
  let q := T.objObjPreimageIso Q
  have h0 : ∀ y : P ⟶ Q, (∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ y ≫ j.hom = y) →
      T.preimage (p.hom ≫ y ≫ q.inv) = 0 := fun y hy => by
    let m : T.objPreimage Q ≅ T.objPreimage Q := ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
    let m' := q.symm ≪≫ T.mapIso m ≪≫ q
    have e : T.preimage (p.hom ≫ y ≫ q.inv) ≫ m.hom = T.preimage (p.hom ≫ y ≫ q.inv) := by
      refine T.map_injective ?_
      have := congrArg (fun t => p.hom ≫ t ≫ q.inv) (hy (Iso.refl _) m')
      simpa [m'] using this
    generalize T.preimage (p.hom ≫ y ≫ q.inv) = x at e
    have h2 : (2 : k) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← e]
      simp [m]
    simpa using h2
  have e := congrArg T.map ((h0 y hy).trans (h0 z hz).symm)
  simpa using e

end Fixed

end FusionFieldTheory.Boundary
