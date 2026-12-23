import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellBasic
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.DiagramSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.GlueMorphisms
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringEdge

/-!
# Strings glue along a vertex

Over one point, diagrams of the Morita 3-category on `[a + 1]`, their strings of length `1` and
the morphisms of these are those on `[a]` and on the last edge that agree at the common vertex.

See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Bergner,
Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013, Definition 3.1; Lurie, On the
classification of topological field theories, arXiv:0905.0465, Definition 2.1.37; Barwick,
Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040, Definition 14.1
(after Segal, 1974).
-/

universe wk

noncomputable section

open CategoryTheory Simplicial

namespace Canon

variable {k : Type wk} [Field k]

namespace LevelCondition

variable {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P]

/-- Strings over a point with equal vertices are isomorphic. -/
theorem nonempty_iso_of_fst_eq {x y : C.StringCat m P (Fin 1)} (h : x.1 0 = y.1 0) :
    Nonempty (x ≅ y) := by
  obtain ⟨V, x⟩ := x
  obtain ⟨W, y⟩ := y
  obtain rfl : V = W := funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h
  exact (LevelString.nonempty_iso_of_subsingleton x y).map (C.stringIncl V).mapIso

end LevelCondition

/-- Restriction of strings over one point along a map of points. -/
abbrev moritaRestr {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] (f : Q →o P) :
    (moritaCondition k).StringCat 1 P R ⥤ (moritaCondition k).StringCat 1 Q R :=
  LevelCondition.restrictStrings (ColourMap.id 1) f OrderHom.id

/-- Restriction twice is restriction along the composite map of points. -/
theorem moritaRestr_comp {P Q Q' R : Type} [Preorder P] [Preorder Q] [Preorder Q'] [Preorder R]
    (f : Q →o P) (g : Q' →o Q) :
    moritaRestr (k := k) (R := R) (f.comp g) = moritaRestr f ⋙ moritaRestr g :=
  LevelCondition.restrictStrings_comp (ColourMap.id 1) f OrderHom.id (ColourMap.id 1) g OrderHom.id

namespace moritaCondition

section Congr

variable {P : Type} [Preorder P] {V W : Fin 2 → (moritaCondition k).Obj 1 P}
  {X Y : (moritaCondition k).StringsWith V} {X' Y' : (moritaCondition k).StringsWith W}

/-- Equal strings have equal edges. -/
theorem heq_edgeFunctor_obj
    (h : ((moritaCondition k).stringIncl V).obj X = ((moritaCondition k).stringIncl W).obj X') :
    HEq ((edgeFunctor V).obj X) ((edgeFunctor W).obj X') := by
  obtain rfl : V = W := congrArg Sigma.fst h
  rw [eq_of_heq (Sigma.mk.inj h).2]

/-- Between equal strings icons are equal exactly when their edges are. -/
theorem heq_stringIncl_map_iff
    (hX : ((moritaCondition k).stringIncl V).obj X = ((moritaCondition k).stringIncl W).obj X')
    (hY : ((moritaCondition k).stringIncl V).obj Y = ((moritaCondition k).stringIncl W).obj Y')
    {η : X ⟶ Y} {θ : X' ⟶ Y'} :
    HEq (((moritaCondition k).stringIncl V).map η) (((moritaCondition k).stringIncl W).map θ) ↔
      HEq ((edgeFunctor V).map η) ((edgeFunctor W).map θ) := by
  obtain rfl : V = W := congrArg Sigma.fst hX
  obtain rfl := eq_of_heq (Sigma.mk.inj hX).2
  obtain rfl := eq_of_heq (Sigma.mk.inj hY).2
  exact ⟨fun h ↦ heq_of_eq
      (congrArg _ (((moritaCondition k).stringIncl V).map_injective (eq_of_heq h))),
    fun h ↦ heq_of_eq (congrArg _ ((edgeFunctor V).map_injective (eq_of_heq h)))⟩

end Congr

section Junction

variable {P Q Q' R : Type} [Preorder P] [Preorder Q] [Preorder Q'] [Preorder R] {f : Q →o P}
  {g : R →o Q} {f' : Q' →o P} {g' : R →o Q'} (e : f.comp g = f'.comp g')
  {V : Fin 2 → (moritaCondition k).Obj 1 P}

include e

/-- A string restricts to one junction from both sides. -/
theorem moritaRestr_moritaRestr {S : Type} [Preorder S]
    (X : (moritaCondition k).StringCat 1 P S) :
    (moritaRestr g).obj ((moritaRestr f).obj X) = (moritaRestr g').obj ((moritaRestr f').obj X) :=
  ((congrArg (fun F ↦ F.obj X) (moritaRestr_comp f g)).symm.trans
    (congrArg (fun φ ↦ (moritaRestr φ).obj X) e)).trans
      (congrArg (fun F ↦ F.obj X) (moritaRestr_comp f' g'))

/-- Icons of restricted strings which agree at the junction have edges which agree there. -/
theorem heq_restrict_edge_map {x y : (moritaCondition k).StringsWith V}
    {η : x.pullback (ColourMap.id 1) f OrderHom.id ⟶ y.pullback (ColourMap.id 1) f OrderHom.id}
    {θ : x.pullback (ColourMap.id 1) f' OrderHom.id ⟶ y.pullback (ColourMap.id 1) f' OrderHom.id}
    (h : HEq ((moritaRestr g).map (((moritaCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) f).map η))
      ((moritaRestr g').map (((moritaCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) f').map θ))) :
    HEq ((CollageHom.restrictFunctor g).map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) f).map η))
      ((CollageHom.restrictFunctor g').map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) f').map θ)) :=
  (heq_stringIncl_map_iff (moritaRestr_moritaRestr e ⟨V, x⟩) (moritaRestr_moritaRestr e ⟨V, y⟩)
    (η := (LevelString.pullbackFunctor (ColourMap.id 1) g OrderHom.id).map η)
    (θ := (LevelString.pullbackFunctor (ColourMap.id 1) g' OrderHom.id).map θ)).1 h

/-- Strings with one junction, and icons of their edges which agree there, have icons which agree
there. -/
theorem heq_moritaRestr_map {x : (moritaCondition k).StringsWith V}
    {s : (moritaCondition k).StringsWith fun β ↦ (V β).pullback (ColourMap.id 1) f}
    {t : (moritaCondition k).StringsWith fun β ↦ (V β).pullback (ColourMap.id 1) f'}
    (hst : (moritaRestr (R := Fin 2) g).obj ⟨_, s⟩ = (moritaRestr (R := Fin 2) g').obj ⟨_, t⟩)
    {η : x.pullback (ColourMap.id 1) f OrderHom.id ⟶ s}
    {θ : x.pullback (ColourMap.id 1) f' OrderHom.id ⟶ t}
    (h : HEq ((CollageHom.restrictFunctor g).map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) f).map η))
      ((CollageHom.restrictFunctor g').map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) f').map θ))) :
    HEq ((moritaRestr g).map (((moritaCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) f).map η))
      ((moritaRestr g').map (((moritaCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) f').map θ)) :=
  (heq_stringIncl_map_iff (moritaRestr_moritaRestr e ⟨V, x⟩) hst
    (η := (LevelString.pullbackFunctor (ColourMap.id 1) g OrderHom.id).map η)
    (θ := (LevelString.pullbackFunctor (ColourMap.id 1) g' OrderHom.id).map θ)).2 h

end Junction

end moritaCondition

namespace CollageHom

universe w

/-- Icons agreeing at a junction still do after one icon is put before both. -/
theorem heq_restrict_map_comp {k : Type w} [Field k] {P Q Q' R : Type} [Preorder P] [Preorder Q]
    [Preorder Q'] [Preorder R] {f : Q →o P} {g : R →o Q} {f' : Q' →o P} {g' : R →o Q'}
    (e : f.comp g = f'.comp g') {B B' : Collage k P} {F G : CollageHom B B'} (ε : F ⟶ G)
    {s : CollageHom (B.restrict f) (B'.restrict f)}
    {t : CollageHom (B.restrict f') (B'.restrict f')}
    (hst : HEq (s.restrict g) (t.restrict g')) {ρ : G.restrict f ⟶ s} {τ : G.restrict f' ⟶ t}
    (h : HEq ((restrictFunctor g).map ρ) ((restrictFunctor g').map τ)) :
    HEq ((restrictFunctor g).map ((restrictFunctor f).map ε ≫ ρ))
      ((restrictFunctor g').map ((restrictFunctor f').map ε ≫ τ)) := by
  have key : ∀ {p q : R →o P} (_ : p = q)
      {X : CollageHom (B.restrict p) (B'.restrict p)}
      {Y : CollageHom (B.restrict q) (B'.restrict q)},
      HEq X Y → ∀ {ρ : G.restrict p ⟶ X} {τ : G.restrict q ⟶ Y}, HEq ρ τ →
      HEq ((restrictFunctor p).map ε ≫ ρ) ((restrictFunctor q).map ε ≫ τ) := by
    intro p q hpq X Y hXY ρ τ hρτ
    subst hpq
    cases hXY
    cases hρτ
    rfl
  refine (heq_of_eq ((restrictFunctor g).map_comp ((restrictFunctor f).map ε) ρ)).trans ?_
  exact (key e hst h).trans
    (heq_of_eq ((restrictFunctor g').map_comp ((restrictFunctor f').map ε) τ).symm)

end CollageHom

open moritaCondition in
/-- A diagram and an edge starting where it ends glue. -/
theorem moritaStrings_exists_glue {a : ℕ} (x : (moritaStrings k).cat 1 a 0)
    (y : (moritaStrings k).cat 1 1 0)
    (h : Nonempty (((moritaStrings k).restrLast 1 a 0).obj x ≅
      ((moritaStrings k).restrFirst 1 0).obj y)) :
    ∃ z, Nonempty (((moritaStrings k).restrFront 1 a 0).obj z ≅ x) ∧
      Nonempty (((moritaStrings k).restrBack 1 a 0).obj z ≅ y) := by
  have e : (x.1 0).pullback (ColourMap.id 1) (lastVertexPoint a) =
      (y.1 0).pullback (ColourMap.id 1) firstVertexPoint :=
    congrFun (LevelCondition.fst_eq h.some.hom) 0
  obtain ⟨z, hz, hf, hb⟩ := CollageData.exists_glue (isMoritaDiagram_collage (x.1 0))
    (isMoritaDiagram_collage (y.1 0)) (congrArg (fun v ↦ collage v) e)
  have hpull : ∀ {n : ℕ} (f : Fin (n + 1) →o Fin (a + 2))
      (v : (moritaCondition k).Obj 1 (Fin (n + 1))),
      z.restrict f = collage v → (ofCollage z hz).pullback (ColourMap.id 1) f = v := by
    intro n f v hv
    rw [eq_ofCollage v, pullback_ofCollage z hz f (hz.restrict _ f)]
    exact Subtype.ext (congrArg LevelData.ofCollage hv)
  exact ⟨LevelCondition.constString (R := Fin 1) (ofCollage z hz),
    LevelCondition.nonempty_iso_of_fst_eq (hpull (frontPoints a) _ hf),
    LevelCondition.nonempty_iso_of_fst_eq (hpull (backPoints a) _ hb)⟩

open moritaCondition in
/-- A morphism of strings of length `1` is known by its front and its last edge. -/
theorem moritaStrings_glue_hom_ext {a : ℕ} {f g : (moritaStrings k).cat 1 (a + 1) 1} (u v : f ⟶ g)
    (h₁ : ((moritaStrings k).restrFront 1 a 1).map u = ((moritaStrings k).restrFront 1 a 1).map v)
    (h₂ : ((moritaStrings k).restrBack 1 a 1).map u = ((moritaStrings k).restrBack 1 a 1).map v) :
    u = v := by
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  obtain rfl : V = W := LevelCondition.fst_eq u
  obtain ⟨η, rfl⟩ := ((moritaCondition k).stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := ((moritaCondition k).stringIncl V).map_surjective v
  refine congrArg _ ((edgeFunctor V).map_injective
    (CollageHom.simplex_glue_hom_ext (isMoritaDiagram_collage (V 0)) ?_ ?_))
  · exact congrArg (edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a)).map
      (((moritaCondition k).stringIncl _).map_injective h₁)
  · exact congrArg (edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a)).map
      (((moritaCondition k).stringIncl _).map_injective h₂)

open moritaCondition in
/-- Morphisms with the same vertices combine when they agree at the common vertex. -/
theorem moritaCondition.exists_glue_hom_strings {a : ℕ}
    {V : Fin 2 → (moritaCondition k).Obj 1 (Fin (a + 2))}
    (x y : (moritaCondition k).StringsWith V)
    (u : (moritaRestr (frontPoints a)).obj ⟨V, x⟩ ⟶ (moritaRestr (frontPoints a)).obj ⟨V, y⟩)
    (v : (moritaRestr (backPoints a)).obj ⟨V, x⟩ ⟶ (moritaRestr (backPoints a)).obj ⟨V, y⟩)
    (h : HEq ((moritaRestr (lastVertexPoint a)).map u) ((moritaRestr firstVertexPoint).map v)) :
    ∃ w : (⟨V, x⟩ : (moritaCondition k).StringCat 1 (Fin (a + 2)) (Fin 2)) ⟶ ⟨V, y⟩,
      (moritaRestr (frontPoints a)).map w = u ∧ (moritaRestr (backPoints a)).map w = v := by
  let Vf := fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a)
  let Vb := fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a)
  obtain ⟨η, rfl⟩ := ((moritaCondition k).stringIncl Vf).map_surjective u
  obtain ⟨θ, rfl⟩ := ((moritaCondition k).stringIncl Vb).map_surjective v
  have hmid := heq_restrict_edge_map (frontPoints_lastVertexPoint a) h
  obtain ⟨ω, h₁, h₂⟩ := CollageHom.exists_simplex_glue_icon (isMoritaDiagram_collage (V 0))
    (F := (edgeFunctor V).obj x) (G := (edgeFunctor V).obj y)
    ((edgeFunctor Vf).map η) ((edgeFunctor Vb).map θ) hmid
  obtain ⟨w, rfl⟩ := (edgeFunctor V).map_surjective ω
  exact ⟨((moritaCondition k).stringIncl V).map w,
    congrArg ((moritaCondition k).stringIncl Vf).map ((edgeFunctor Vf).map_injective h₁),
    congrArg ((moritaCondition k).stringIncl Vb).map ((edgeFunctor Vb).map_injective h₂)⟩

open moritaCondition in
/-- Strings with given vertices combine when they agree at the common vertex. -/
theorem moritaCondition.exists_glue_edge_strings {a : ℕ}
    (V : Fin 2 → (moritaCondition k).Obj 1 (Fin (a + 2)))
    (x : (moritaCondition k).StringsWith fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a))
    (y : (moritaCondition k).StringsWith fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a))
    (h : (moritaRestr (R := Fin 2) (lastVertexPoint a)).obj ⟨_, x⟩ =
      (moritaRestr (R := Fin 2) firstVertexPoint).obj ⟨_, y⟩) :
    ∃ (f : (moritaCondition k).StringsWith V)
      (u : (moritaRestr (frontPoints a)).obj ⟨V, f⟩ ≅ ⟨_, x⟩)
      (v : (moritaRestr (backPoints a)).obj ⟨V, f⟩ ≅ ⟨_, y⟩),
      HEq ((moritaRestr (lastVertexPoint a)).map u.hom)
        ((moritaRestr firstVertexPoint).map v.hom) := by
  have hp := frontPoints_lastVertexPoint a
  let Vf := fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a)
  let Vb := fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a)
  have hmid := heq_edgeFunctor_obj h
  obtain ⟨F, u₀, v₀, hj⟩ := CollageHom.exists_simplex_glue_hom (isMoritaDiagram_collage (V 0))
    (B' := collage (V 1)) ((edgeFunctor Vf).obj x) ((edgeFunctor Vb).obj y) hmid
  let F' := (edgeFunctor V).objPreimage F
  let ε := (edgeFunctor V).objObjPreimageIso F
  let u₁ : F'.pullback (ColourMap.id 1) (frontPoints a) OrderHom.id ≅ x :=
    (edgeFunctor Vf).preimageIso ((CollageHom.restrictFunctor (frontPoints a)).mapIso ε ≪≫ u₀)
  let v₁ : F'.pullback (ColourMap.id 1) (backPoints a) OrderHom.id ≅ y :=
    (edgeFunctor Vb).preimageIso ((CollageHom.restrictFunctor (backPoints a)).mapIso ε ≪≫ v₀)
  refine ⟨F', ((moritaCondition k).stringIncl Vf).mapIso u₁,
    ((moritaCondition k).stringIncl Vb).mapIso v₁, heq_moritaRestr_map hp h ?_⟩
  have hu : (edgeFunctor Vf).map u₁.hom =
      (CollageHom.restrictFunctor (frontPoints a)).map ε.hom ≫ u₀.hom :=
    (edgeFunctor Vf).map_preimage _
  have hv : (edgeFunctor Vb).map v₁.hom =
      (CollageHom.restrictFunctor (backPoints a)).map ε.hom ≫ v₀.hom :=
    (edgeFunctor Vb).map_preimage _
  refine (heq_of_eq (congrArg (CollageHom.restrictFunctor (lastVertexPoint a)).map hu)).trans ?_
  exact (CollageHom.heq_restrict_map_comp hp ε.hom hmid hj).trans
    (heq_of_eq (congrArg (CollageHom.restrictFunctor firstVertexPoint).map hv).symm)

/-- Morphisms of the front and of the last edge with one middle combine. -/
theorem moritaStrings_exists_glue_hom {a : ℕ} {f g : (moritaStrings k).cat 1 (a + 1) 1}
    (hs : (moritaStrings k).SameEnds f g)
    (u : ((moritaStrings k).restrFront 1 a 1).obj f ⟶ ((moritaStrings k).restrFront 1 a 1).obj g)
    (v : ((moritaStrings k).restrBack 1 a 1).obj f ⟶ ((moritaStrings k).restrBack 1 a 1).obj g)
    (h : HEq (((moritaStrings k).restrLast 1 a 1).map u)
      (((moritaStrings k).restrFirst 1 1).map v)) :
    ∃ w : f ⟶ g, ((moritaStrings k).restrFront 1 a 1).map w = u ∧
      ((moritaStrings k).restrBack 1 a 1).map w = v := by
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  obtain rfl : V = W := funext fun β ↦ by
    fin_cases β
    · exact congrFun (LevelCondition.fst_eq (hs 1).some.hom) 0
    · exact congrFun (LevelCondition.fst_eq (hs 0).some.hom) 0
  exact moritaCondition.exists_glue_hom_strings x y u v h

/-- Strings of length `1` of the front and of the last edge with one middle combine between any
ends with the ends as restrictions. -/
theorem moritaStrings_exists_glue_edge {a : ℕ} (z : Fin 2 → (moritaStrings k).cat 1 (a + 1) 0)
    (s : (moritaStrings k).cat 1 a 1) (t : (moritaStrings k).cat 1 1 1)
    (hst : ((moritaStrings k).restrLast 1 a 1).obj s = ((moritaStrings k).restrFirst 1 1).obj t)
    (hz : ∀ i : Fin 2,
      Nonempty (((moritaStrings k).restrB 1 a (SimplexCategory.δ i)).obj s ≅
        ((moritaStrings k).restrFront 1 a 0).obj (z i)) ∧
      Nonempty (((moritaStrings k).restrB 1 1 (SimplexCategory.δ i)).obj t ≅
        ((moritaStrings k).restrBack 1 a 0).obj (z i))) :
    ∃ (f : (moritaStrings k).cat 1 (a + 1) 1)
      (u : ((moritaStrings k).restrFront 1 a 1).obj f ≅ s)
      (v : ((moritaStrings k).restrBack 1 a 1).obj f ≅ t),
      (∀ i : Fin 2,
        Nonempty (((moritaStrings k).restrB 1 (a + 1) (SimplexCategory.δ i)).obj f ≅ z i)) ∧
        HEq (((moritaStrings k).restrLast 1 a 1).map u.hom)
          (((moritaStrings k).restrFirst 1 1).map v.hom) := by
  let V : Fin 2 → (moritaCondition k).Obj 1 (Fin (a + 2)) := ![(z 1).1 0, (z 0).1 0]
  obtain ⟨S, x⟩ := s
  obtain ⟨T, y⟩ := t
  obtain rfl : S = fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a) := funext fun β ↦ by
    fin_cases β
    · exact congrFun (LevelCondition.fst_eq (hz 1).1.some.hom) 0
    · exact congrFun (LevelCondition.fst_eq (hz 0).1.some.hom) 0
  obtain rfl : T = fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a) := funext fun β ↦ by
    fin_cases β
    · exact congrFun (LevelCondition.fst_eq (hz 1).2.some.hom) 0
    · exact congrFun (LevelCondition.fst_eq (hz 0).2.some.hom) 0
  obtain ⟨f, u, v, huv⟩ := moritaCondition.exists_glue_edge_strings V x y hst
  exact ⟨⟨V, f⟩, u, v,
    fun i ↦ LevelCondition.nonempty_iso_of_fst_eq (by fin_cases i <;> rfl), huv⟩

end Canon

end
