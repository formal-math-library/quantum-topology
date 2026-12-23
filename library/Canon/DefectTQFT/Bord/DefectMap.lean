import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.FurtherTheory.DefectMap.Relabel

/-!
# Morphisms of defect data

A morphism of defect data maps labels to labels so that the spheres around a label go to those
around its image.  It induces a symmetric monoidal functor between the categories of decorated
bordisms, which changes the labels of all strata.

## Main definitions

* `FurtherTheory.DefectMap D D'`: morphisms of defect data.
* `FurtherTheory.DefectMap.functor h`: the induced functor.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ}

/-- A morphism of defect data: maps of the labels of every dimension under which the class of the
decorated sphere around a label goes to that around its image.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.16 -/
structure DefectMap (D D' : DefectData.{u} n) where
  /-- The maps of labels. -/
  label : ∀ i, D.Label i → D'.Label i
  /-- They commute with the adjacency maps. -/
  mk_mapLabel : ∀ (i : Fin n) (x : D.Label i.castSucc) (ε : ℤˣ)
    (S : StratifiedComplex D.Label (i + 1)), Class.mk S = D.adjacency i x ε →
      Class.mk (S.mapLabel label) = D'.adjacency i (label _ x) ε

/-- A bordism is determined by its complex and the maps of its ends. -/
theorem toPrebordism_injective {D : DefectData.{u} n} {X Y : DefectObj D} {M N : DefectBordism X Y}
    (h : M.toPrebordism = N.toPrebordism) : M = N := by
  cases M
  cases N
  simp only [DefectBordism.toPrebordism, Prebordism.mk] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

namespace DefectMap

variable {D D' : DefectData.{u} n} (h : DefectMap D D')

/-- The object with its labels changed. -/
def obj (X : DefectObj D) : DefectObj D' where
  complex := X.complex.mapLabel h.label
  isModelled v hv :=
    (X.isModelled v ((vertices_mapLabel h.label X.complex).subset hv)).mapLabel _ h.mk_mapLabel

variable {X Y W : DefectObj D}

/-- The data of a bordism with its labels changed. -/
def prebordism (M : Prebordism X Y) : Prebordism (h.obj X) (h.obj Y) :=
  .mk (M.complex.mapLabel h.label) M.inMap M.outMap

/-- The bordism with its labels changed. -/
def bordism (M : DefectBordism X Y) : DefectBordism (h.obj X) (h.obj Y) where
  complex := M.complex.mapLabel h.label
  inMap := M.inMap
  outMap := M.outMap
  injOn_in := (vertices_mapLabel h.label X.complex) ▸ M.injOn_in
  injOn_out := (vertices_mapLabel h.label Y.complex) ▸ M.injOn_out
  label_in s hs := congrArg (Option.map _) (M.label_in s ((faces_mapLabel h.label _).subset hs))
  label_out s hs := congrArg (Option.map _) (M.label_out s ((faces_mapLabel h.label _).subset hs))
  disjoint_ends := by
    show Disjoint (M.inMap '' (X.complex.mapLabel h.label).vertices)
      (M.outMap '' (Y.complex.mapLabel h.label).vertices)
    rw [vertices_mapLabel, vertices_mapLabel]
    exact M.disjoint_ends
  isModelled v hv hi ho := by
    refine (M.isModelled v ((vertices_mapLabel h.label _).subset hv) ?_ ?_).mapLabel _ h.mk_mapLabel
    · rwa [← vertices_mapLabel h.label X.complex]
    · rwa [← vertices_mapLabel h.label Y.complex]
  cone_in v hv := by
    have e := EquivalentRel.mapLabel h.label
      (M.cone_in v ((vertices_mapLabel h.label X.complex).subset hv))
    show EquivalentRel ((X.complex.mapLabel h.label).link v).faces
      ((M.complex.mapLabel h.label).link (M.inMap v), M.inMap)
      ((X.complex.mapLabel h.label).endCone v (-1), (· + 1))
    rwa [link_mapLabel, link_mapLabel, faces_mapLabel, endCone_mapLabel]
  cone_out v hv := by
    have e := EquivalentRel.mapLabel h.label
      (M.cone_out v ((vertices_mapLabel h.label Y.complex).subset hv))
    show EquivalentRel ((Y.complex.mapLabel h.label).link v).faces
      ((M.complex.mapLabel h.label).link (M.outMap v), M.outMap)
      ((Y.complex.mapLabel h.label).endCone v 1, (· + 1))
    rwa [link_mapLabel, link_mapLabel, faces_mapLabel, endCone_mapLabel]

/-- Cylinders go to cylinders. -/
theorem prism_mapLabel (K : StratifiedComplex D.Label 1) :
    Prebordism.prism (D := D') (K.mapLabel h.label) =
      (Prebordism.prism K).mapLabel h.label := by
  have hl : ∀ s, (Prebordism.prism (D := D') (K.mapLabel h.label)).label s =
      ((Prebordism.prism K).mapLabel h.label).label s := fun s => by
    show (if _ then _ else _) = Option.map _ (if _ then _ else _)
    split_ifs <;> rfl
  exact StratifiedComplex.ext (funext hl) (funext fun s =>
    topOrient_mapLabel h.label 0 hl (g := fun s => K.orient (s.image (· / 3)) *
      (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1)) (fun s _ => rfl) s)

/-- Gluing commutes with a change of labels. -/
theorem prebordism_comp (M : Prebordism X Y) (N : Prebordism Y W) :
    h.prebordism (M.comp N) = (h.prebordism M).comp (h.prebordism N) := by
  refine Prebordism.ext ?_ rfl rfl
  show StratifiedComplex.mapLabel h.label ((StratifiedComplex.union _ _).union _) =
    (StratifiedComplex.union _ _).union _
  rw [← union_mapLabel, ← union_mapLabel, ← map_mapLabel, ← map_mapLabel, ← map_mapLabel,
    ← prism_mapLabel]
  rfl

/-- Isomorphic bordisms stay isomorphic after a change of labels. -/
theorem isoRelEnds_prebordism {M N : Prebordism X Y} (e : M.IsoRelEnds N) :
    (h.prebordism M).IsoRelEnds (h.prebordism N) := by
  obtain ⟨e, hi, ho⟩ := e
  refine ⟨e.mapLabel h.label, ?_, ?_⟩
  · show Iso.Fixes _ (X.complex.mapLabel h.label).faces _ _
    rw [faces_mapLabel]
    intro s hs w h0 h1
    obtain ⟨x, hx, hx'⟩ := hi s hs w h0 h1
    exact ⟨(Homeomorph.setCongr (points_mapLabel h.label M.complex)).symm x, hx, hx'⟩
  · show Iso.Fixes _ (Y.complex.mapLabel h.label).faces _ _
    rw [faces_mapLabel]
    intro s hs w h0 h1
    obtain ⟨x, hx, hx'⟩ := ho s hs w h0 h1
    exact ⟨(Homeomorph.setCongr (points_mapLabel h.label M.complex)).symm x, hx, hx'⟩

theorem prebordism_cylinder (X : DefectObj D) :
    h.prebordism (Prebordism.cylinder X) = Prebordism.cylinder (h.obj X) :=
  Prebordism.ext (h.prism_mapLabel X.complex).symm rfl rfl

theorem bordism_equivalent {M N : DefectBordism X Y} (e : M.Equivalent N) :
    (h.bordism M).Equivalent (h.bordism N) := by
  have e' := h.isoRelEnds_prebordism e
  simp only [Prebordism.collared, prebordism_comp, prebordism_cylinder] at e'
  exact e'

/-- The functor on the categories of decorated bordisms that a morphism of defect data induces: it
changes the labels of all strata.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.20 -/
def functor : DefectObj D ⥤ DefectObj D' where
  obj := h.obj
  map := Quotient.map h.bordism fun _ _ => h.bordism_equivalent
  map_id X := congrArg (Quotient.mk _) (toPrebordism_injective (h.prebordism_cylinder X))
  map_comp φ ψ := φ.inductionOn fun M => ψ.inductionOn fun N =>
    congrArg (Quotient.mk _) (toPrebordism_injective
      (h.prebordism_comp M.toPrebordism N.toPrebordism))

/-- An object with its complex written differently. -/
def objIso {A B : DefectObj D} (e : B.complex = A.complex) : A ≅ B :=
  DefectObj.renameIso id id (Set.injOn_id _) (e.trans map_id.symm) (Set.injOn_id _)
    (e.symm.trans map_id.symm) fun _ _ => rfl

theorem objIso_self_hom {A : DefectObj D} (e : A.complex = A.complex) : (objIso e).hom = 𝟙 A :=
  DefectObj.renameHom_eq_id fun _ _ => rfl

/-- Bordisms with the same data between objects with the same complexes represent the same
morphism. -/
theorem toHom_comp_objIso {A A' B B' : DefectObj D} (M : DefectBordism A B)
    (M' : DefectBordism A' B') (eA : A'.complex = A.complex) (eB : B'.complex = B.complex)
    (hc : M.complex = M'.complex) (hi : M.inMap = M'.inMap) (ho : M.outMap = M'.outMap) :
    M.toHom ≫ (objIso eB).hom = (objIso eA).hom ≫ M'.toHom := by
  obtain ⟨K, hK⟩ := A
  obtain ⟨L, hL⟩ := B
  obtain ⟨K', hK'⟩ := A'
  obtain ⟨L', hL'⟩ := B'
  obtain rfl : K' = K := eA
  obtain rfl : L' = L := eB
  have hMM : M = M' := toPrebordism_injective (Prebordism.ext hc hi ho)
  rw [hMM]
  exact (congrArg (M'.toHom ≫ ·) (objIso_self_hom _)).trans ((Category.comp_id _).trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ M'.toHom) (objIso_self_hom _)).symm))

theorem complex_tensor (X Y : DefectObj D) :
    (h.obj (X ⊗ Y)).complex = (h.obj X ⊗ h.obj Y).complex := by
  show ((X.complex.map _).union _).mapLabel h.label =
    ((X.complex.mapLabel h.label).map _).union ((Y.complex.mapLabel h.label).map _)
  rw [map_mapLabel, map_mapLabel, union_mapLabel]

/-- Renamings stay renamings. -/
theorem map_renameHom {A B : DefectObj D} (g : ℕ → ℕ) (hg : Set.InjOn g A.complex.vertices)
    (hB : B.complex = A.complex.map g) :
    h.functor.map (DefectObj.renameHom g hg hB) =
      DefectObj.renameHom (M := h.obj A) (N := h.obj B) g
        ((vertices_mapLabel h.label A.complex) ▸ hg)
        ((congrArg _ hB).trans (map_mapLabel h.label A.complex g).symm) := by
  refine congrArg (Quotient.mk _) (toPrebordism_injective (Prebordism.ext
    (h.prism_mapLabel A.complex).symm rfl ?_))
  show (fun w => 3 * Function.invFunOn g A.complex.vertices w + 2) =
    fun w => 3 * Function.invFunOn g (A.complex.mapLabel h.label).vertices w + 2
  rw [vertices_mapLabel]

theorem tensor_comp_objIso {X X' Y Y' : DefectObj D} (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    (h.functor.map φ ⊗ₘ h.functor.map ψ) ≫ (objIso (h.complex_tensor X' Y')).hom =
      (objIso (h.complex_tensor X Y)).hom ≫ h.functor.map (φ ⊗ₘ ψ) := by
  obtain ⟨M, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨N, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  refine toHom_comp_objIso ((h.bordism M).tensor (h.bordism N)) (h.bordism (M.tensor N))
    (h.complex_tensor X Y) (h.complex_tensor X' Y') ?_ rfl rfl
  show ((M.complex.mapLabel h.label).map _).union ((N.complex.mapLabel h.label).map _) =
    ((M.complex.map _).union _).mapLabel h.label
  rw [map_mapLabel, map_mapLabel, union_mapLabel]
  rfl

theorem pairMap_id : pairMap id id = id := by
  funext v
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · rw [show v = 2 * (v / 2) by omega, pairMap_two_mul]
    rfl
  · rw [show v = 2 * (v / 2) + 1 by omega, pairMap_two_mul_add_one]
    rfl

theorem renameHom_comp_comp {A B C E B' C' : DefectObj D} {a b c a' b' c' : ℕ → ℕ}
    {ha : Set.InjOn a A.complex.vertices} {hB : B.complex = A.complex.map a}
    {hb : Set.InjOn b B.complex.vertices} {hC : C.complex = B.complex.map b}
    {hc : Set.InjOn c C.complex.vertices} {hE : E.complex = C.complex.map c}
    {ha' : Set.InjOn a' A.complex.vertices} {hB' : B'.complex = A.complex.map a'}
    {hb' : Set.InjOn b' B'.complex.vertices} {hC' : C'.complex = B'.complex.map b'}
    {hc' : Set.InjOn c' C'.complex.vertices} {hE' : E.complex = C'.complex.map c'}
    (e : ∀ v, c (b (a v)) = c' (b' (a' v))) :
    DefectObj.renameHom a ha hB ≫ DefectObj.renameHom b hb hC ≫ DefectObj.renameHom c hc hE =
      DefectObj.renameHom a' ha' hB' ≫ DefectObj.renameHom b' hb' hC' ≫
        DefectObj.renameHom c' hc' hE' := by
  rw [DefectObj.renameHom_comp, DefectObj.renameHom_comp, DefectObj.renameHom_comp,
    DefectObj.renameHom_comp]
  exact DefectObj.renameHom_congr fun v _ => e v

theorem renameHom_comp_eq_comp {A B E B' : DefectObj D} {a b a' b' : ℕ → ℕ}
    {ha : Set.InjOn a A.complex.vertices} {hB : B.complex = A.complex.map a}
    {hb : Set.InjOn b B.complex.vertices} {hE : E.complex = B.complex.map b}
    {ha' : Set.InjOn a' A.complex.vertices} {hB' : B'.complex = A.complex.map a'}
    {hb' : Set.InjOn b' B'.complex.vertices} {hE' : E.complex = B'.complex.map b'}
    (e : ∀ v, b (a v) = b' (a' v)) :
    DefectObj.renameHom a ha hB ≫ DefectObj.renameHom b hb hE =
      DefectObj.renameHom a' ha' hB' ≫ DefectObj.renameHom b' hb' hE' := by
  rw [DefectObj.renameHom_comp, DefectObj.renameHom_comp]
  exact DefectObj.renameHom_congr fun v _ => e v

theorem renameHom_eq_comp_comp {A B C E : DefectObj D} {a b c d : ℕ → ℕ}
    {ha : Set.InjOn a A.complex.vertices} {hB : B.complex = A.complex.map a}
    {hb : Set.InjOn b B.complex.vertices} {hC : C.complex = B.complex.map b}
    {hc : Set.InjOn c C.complex.vertices} {hE : E.complex = C.complex.map c}
    {hd : Set.InjOn d A.complex.vertices} {hE' : E.complex = A.complex.map d}
    (e : ∀ v, d v = c (b (a v))) :
    DefectObj.renameHom d hd hE' = DefectObj.renameHom a ha hB ≫ DefectObj.renameHom b hb hC ≫
      DefectObj.renameHom c hc hE := by
  rw [DefectObj.renameHom_comp, DefectObj.renameHom_comp]
  exact DefectObj.renameHom_congr fun v _ => e v

/-- The functor of a morphism of defect data is monoidal. -/
def coreMonoidal : h.functor.CoreMonoidal where
  εIso := objIso rfl
  μIso X Y := objIso (h.complex_tensor X Y)
  μIso_hom_natural_left φ X' := by
    have e := h.tensor_comp_objIso φ (𝟙 X')
    rw [CategoryTheory.Functor.map_id] at e
    exact e
  μIso_hom_natural_right X' φ := by
    have e := h.tensor_comp_objIso (𝟙 X') φ
    rw [CategoryTheory.Functor.map_id] at e
    exact e
  associativity X Y Z := by
    show DefectObj.tensorMor (DefectObj.renameHom id _ _) (𝟙 _) ≫ DefectObj.renameHom id _ _ ≫
        h.functor.map (DefectObj.renameHom assocRename _ _) =
      DefectObj.renameHom assocRename _ _ ≫
        DefectObj.tensorMor (𝟙 _) (DefectObj.renameHom id _ _) ≫ DefectObj.renameHom id _ _
    simp only [map_renameHom, DefectObj.id_eq_renameHom, DefectObj.tensorMor_renameHom]
    exact renameHom_comp_comp fun v => by simp [pairMap_id]
  left_unitality X := by
    show DefectObj.renameHom (· / 2) _ _ =
      DefectObj.tensorMor (DefectObj.renameHom id _ _) (𝟙 _) ≫ DefectObj.renameHom id _ _ ≫
        h.functor.map (DefectObj.renameHom (· / 2) _ _)
    simp only [map_renameHom, DefectObj.id_eq_renameHom, DefectObj.tensorMor_renameHom]
    exact renameHom_eq_comp_comp fun v => by simp [pairMap_id]
  right_unitality X := by
    show DefectObj.renameHom (· / 2) _ _ =
      DefectObj.tensorMor (𝟙 _) (DefectObj.renameHom id _ _) ≫ DefectObj.renameHom id _ _ ≫
        h.functor.map (DefectObj.renameHom (· / 2) _ _)
    simp only [map_renameHom, DefectObj.id_eq_renameHom, DefectObj.tensorMor_renameHom]
    exact renameHom_eq_comp_comp fun v => by simp [pairMap_id]

instance : h.functor.Monoidal := h.coreMonoidal.toMonoidal

theorem μ_eq (X Y : DefectObj D) :
    Functor.LaxMonoidal.μ h.functor X Y = (objIso (h.complex_tensor X Y)).hom :=
  rfl

theorem ε_eq : Functor.LaxMonoidal.ε h.functor = (objIso (A := 𝟙_ _) (B := h.obj (𝟙_ _)) rfl).hom :=
  rfl

/-- The functor of a morphism of defect data is symmetric. -/
instance : h.functor.Braided where
  braided X Y := by
    show DefectObj.renameHom id _ _ ≫ h.functor.map (DefectObj.renameHom swapRename _ _) =
      DefectObj.renameHom swapRename _ _ ≫ DefectObj.renameHom id _ _
    rw [map_renameHom]
    exact renameHom_comp_eq_comp fun v => rfl

end DefectMap

end FurtherTheory
