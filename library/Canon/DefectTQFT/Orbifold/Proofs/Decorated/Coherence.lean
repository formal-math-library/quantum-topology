/-
Decorated duals of the coherence bordisms.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.Family
import Canon.DefectTQFT.Orbifold.Proofs.Family.Renumber

/-!
# Decorated duals of disjoint unions and of relabelled ends

* `DefectTQFT.OrbifoldLabels.Decoration.triangulates_tensor`: products of triangulations
  triangulate products.
* `DefectTQFT.OrbifoldLabels.Decoration.toHom_relabelOut`: relabelling the outgoing end along an
  increasing correspondence of the vertices renumbers the decorated dual.
* `DefectTQFT.OrbifoldLabels.Decoration.triangulates_associator`, `triangulates_leftUnitor`,
  `triangulates_rightUnitor`: the coherence bordisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT

open FullEndsTriangulation

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D}
  {X Y X' Y' P : BordismB.ClosedOrientedManifold m}

/-- Regrouping a product of three morphisms of which the first two are read through other
objects. -/
theorem tensorHom_comp_comp_eq {C : Type*} [Category C] [MonoidalCategory C]
    {a b c s s' S S' t : C} (f : a ⟶ a) (g : b ⟶ b) (h : c ⟶ c) (p : s ⟶ a ⊗ b) (q : a ⊗ b ⟶ s')
    (j : s' ⊗ c ⟶ S) (r : S ⟶ S') (k : b ⊗ c ⟶ t) (l : a ⊗ t ⟶ S')
    (e : q ▷ c ≫ j ≫ r = (α_ a b c).hom ≫ a ◁ k ≫ l) :
    ((p ≫ (f ⊗ₘ g) ≫ q) ⊗ₘ h) ≫ j ≫ r =
      p ▷ c ≫ (α_ a b c).hom ≫ (f ⊗ₘ g ⊗ₘ h) ≫ a ◁ k ≫ l := by
  rw [← associator_naturality_assoc, ← e, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp

/-- A renaming of a sum with the unit which sends each odd vertex to its half is the left
unitor. -/
theorem renameHom_eq_leftUnitor {E M : DefectObj D} (h : 𝟙_ (DefectObj D) = E) {β : ℕ → ℕ}
    (hβ : Set.InjOn β (E ⊗ M).complex.vertices) (hN : M.complex = (E ⊗ M).complex.map β)
    (hv : ∀ v ∈ M.complex.vertices, β (2 * v + 1) = v) :
    DefectObj.renameHom β hβ hN = eqToHom h.symm ▷ M ≫ (λ_ M).hom := by
  subst h
  rw [eqToHom_refl, id_whiskerRight, Category.id_comp]
  refine DefectObj.renameHom_congr fun v hv' => ?_
  rcases mem_vertices_tensor _ M v hv' with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · change (StratifiedComplex.empty D.Label 1).label {a} |>.isSome at ha
    simp [StratifiedComplex.empty] at ha
  · rw [hv a ha]
    omega

/-- A renaming of a sum with the unit which sends each even vertex to its half is the right
unitor. -/
theorem renameHom_eq_rightUnitor {E M : DefectObj D} (h : 𝟙_ (DefectObj D) = E) {β : ℕ → ℕ}
    (hβ : Set.InjOn β (M ⊗ E).complex.vertices) (hN : M.complex = (M ⊗ E).complex.map β)
    (hv : ∀ v ∈ M.complex.vertices, β (2 * v) = v) :
    DefectObj.renameHom β hβ hN = M ◁ eqToHom h.symm ≫ (ρ_ M).hom := by
  subst h
  rw [eqToHom_refl, whiskerLeft_id, Category.id_comp]
  refine DefectObj.renameHom_congr fun v hv' => ?_
  rcases mem_vertices_tensor M _ v hv' with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [hv a ha]
    omega
  · change (StratifiedComplex.empty D.Label 1).label {a} |>.isSome at ha
    simp [StratifiedComplex.empty] at ha

namespace OrbifoldLabels.Decoration

variable (Δ : A.Decoration)

/-- The product of the decorated duals of two manifolds is that of their disjoint union. -/
abbrev unionIso (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y) :
    Δ.obj τ₁ ⊗ Δ.obj τ₂ ≅ Δ.obj (X := X ⊗ Y) (τ₁.sum τ₂) :=
  Δ.sumIso OrderedTriangulation.isSum_sum

variable {W : BordismB X Y} {W' : BordismB X' Y'} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ₁' : OrderedTriangulation X'} {τ₂' : OrderedTriangulation Y'}
  {τ₃ : OrderedTriangulation P}

/-- The decorated dual of a disjoint union of triangulations with full ends represents the
product of theirs. -/
theorem toHom_sum (F : FullEndsTriangulation W τ₁.toTriangulation τ₂.toTriangulation)
    (F' : FullEndsTriangulation W' τ₁'.toTriangulation τ₂'.toTriangulation) :
    (Δ.bordism (X := X ⊗ X') (Y := Y ⊗ Y') (W := W.sum W') (τ₁ := τ₁.sum τ₁') (τ₂ := τ₂.sum τ₂')
        (F.sum F').toBordismTriangulation).toHom =
      (Δ.unionIso τ₁ τ₁').inv ≫ ((Δ.bordism F.toBordismTriangulation).toHom ⊗ₘ
        (Δ.bordism F'.toBordismTriangulation).toHom) ≫ (Δ.unionIso τ₂ τ₂').hom :=
  Δ.toHom_eq_of_parts OrderedTriangulation.isSum_sum
    (Δ.obj_complex_of_isSum OrderedTriangulation.isSum_sum).1
    (Δ.obj_complex_of_isSum OrderedTriangulation.isSum_sum).2
    (fun v _ => sumBarycentre_two_mul _ _ v) (fun v _ => sumBarycentre_two_mul_add_one _ _ v)
    strictMono_inlV strictMono_inrV (fun a b => inlV_ne_inrV a b) (fun _ => mem_sum_faces)
    (fun a => sumCasesV_inlV (fun a => inlV (F.ι₀ a)) (fun a => inrV (F'.ι₀ a)) a)
    (fun a => sumCasesV_inrV (fun a => inlV (F.ι₀ a)) (fun a => inrV (F'.ι₀ a)) a)
    (fun a => sumCasesV_inlV (fun a => inlV (F.ι₁ a)) (fun a => inrV (F'.ι₁ a)) a)
    (fun a => sumCasesV_inrV (fun a => inlV (F.ι₁ a)) (fun a => inrV (F'.ι₁ a)) a)
    (fun _ _ h => sum_sign_inlV F F' h) (fun _ _ h => sum_sign_inrV F F' h)

/-- A triangulation with full ends is the one that it becomes without its signs. -/
theorem _root_.DefectTQFT.BordismTriangulation.IsFull.eq_toBordismTriangulation
    {t : BordismTriangulation W τ₁ τ₂} (h : t.IsFull) :
    t = h.toFullEnds.toBordismTriangulation := by
  have hs := t.sign_eq h.toFullEnds.isFundamentalCycle_sign
  revert hs
  generalize hε : h.toFullEnds.sign = ε
  intro hs
  cases t
  simp only at hs
  subst hs
  simp only [FullEndsTriangulation.toBordismTriangulation, hε]
  rfl

/-- Products of triangulations triangulate products. -/
theorem triangulates_tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Δ.obj τ₁ ⟶ Δ.obj τ₂}
    {φ' : Δ.obj τ₁' ⟶ Δ.obj τ₂'} (h : Δ.family.Triangulates f τ₁ τ₂ φ)
    (h' : Δ.family.Triangulates g τ₁' τ₂' φ') :
    Δ.family.Triangulates (f ⊗ₘ g) (τ₁.sum τ₁') (τ₂.sum τ₂')
      ((Δ.unionIso τ₁ τ₁').inv ≫ (φ ⊗ₘ φ') ≫ (Δ.unionIso τ₂ τ₂').hom) := by
  obtain ⟨V, T, hT, rfl, rfl⟩ := h
  obtain ⟨V', T', hT', rfl, rfl⟩ := h'
  refine ⟨_, _, (hT.toFullEnds.sum hT'.toFullEnds).isFull_toBordismTriangulation, rfl, ?_⟩
  refine (Δ.toHom_sum hT.toFullEnds hT'.toFullEnds).trans ?_
  rw [← hT.eq_toBordismTriangulation, ← hT'.eq_toBordismTriangulation]
  rfl

open scoped Manifold ContDiff in
/-- A triangulation corresponding increasingly to another has as decorated dual that of the
other, renumbered. -/
theorem obj_complex_of_endIso {τ : OrderedTriangulation X} {τ' : OrderedTriangulation P}
    (g : X.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : X.orientation.Preserves P.orientation g)
    {φ : P.carrier → X.carrier} (E : EndIso τ'.toTriangulation τ.toTriangulation φ)
    (hφ : ∀ x, g.symm x = φ x) (hE : StrictMono E.e) :
    Set.InjOn (partBarycentre E.e.symm) (Δ.obj τ).complex.vertices ∧
      (Δ.obj τ').complex = (Δ.obj τ).complex.map (partBarycentre E.e.symm) := by
  classical
  have hE' : StrictMono E.e.symm := fun a b hab => hE.lt_iff_lt.1 (by simpa using hab)
  have hmem : ∀ t ∈ τ.toTriangulation.faces, t.image E.e.symm ∈ τ'.toTriangulation.faces :=
    fun t ht => (E.mem_iff _).1 (by simpa [Finset.image_image] using ht)
  have hsign : ∀ (s : τ.toTriangulation.Simplex m) (s' : τ'.toTriangulation.Simplex m),
      s'.1 = s.1.image E.e.symm → τ'.sign s' = τ.sign s := fun s s' hs =>
    τ.sign_eq_of_injective τ' (g.contMDiff.of_le (by simp)) g.injective hg
      (TriangulationB.toSingular_eq_comp hE' (fun y y' hy => by
        refine ((g.apply_symm_apply _).symm.trans (congrArg g (hφ _))).trans (congrArg g ?_)
        exact (E.apply y' y fun v => ((hy (E.e v)).symm.trans (by simp))).symm) s s' hs)
  rw [show (Δ.obj τ').complex = _ from Δ.obj_complex τ',
    show (Δ.obj τ).complex = _ from Δ.obj_complex τ]
  exact A.dualComplex_eq_map hE' (by omega) hmem
    (fun s hs => ⟨s.image E.e, (E.mem_iff s).2 hs, by simp [Finset.image_image]⟩)
    fun t ht hd => extendSign_eq_of_image hE'.injective hmem hsign ht (by omega)

open scoped Manifold ContDiff in
/-- A triangulation read through another parametrisation of the outgoing end represents the
decorated dual followed by the renumbering of that end. -/
theorem toHom_relabelOut
    (F : FullEndsTriangulation W τ₁.toTriangulation τ₂.toTriangulation)
    (g : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : Y.orientation.Preserves P.orientation g)
    {φ : P.carrier → Y.carrier} (E : EndIso τ₃.toTriangulation τ₂.toTriangulation φ)
    (hφ : ∀ x, g.symm x = φ x) (hE : StrictMono E.e) :
    (Δ.bordism (F.relabelOut g hg E hφ (F.strictMono₁.comp hE)).toBordismTriangulation).toHom =
      (Δ.bordism F.toBordismTriangulation).toHom ≫ DefectObj.renameHom (partBarycentre E.e.symm)
        (Δ.obj_complex_of_endIso g hg E hφ hE).1 (Δ.obj_complex_of_endIso g hg E hφ hE).2 := by
  refine (DefectBordism.toHom_comp_renameHom _ _ ?_ (fun v _ => ?_) fun v _ => ?_).symm
  · rw [Δ.bordism_complex, Δ.bordism_complex]
    exact congrArg (fun ε => A.dualComplex 0 F.T.complex.toPreAbstractSimplicialComplex
      (extendSign ε)) (F.relabelOut_sign g hg E hφ (F.strictMono₁.comp hE))
  · simp only [Δ.bordism_inMap]
    rfl
  · simp only [Δ.bordism_outMap, endBarycentre_eq, partBarycentre_comp]
    exact congrArg (partBarycentre · v) (funext fun a =>
      congrArg F.ι₁ (E.e.apply_symm_apply a))

variable {Z : BordismB.ClosedOrientedManifold m}

/-- Every triangulation of a manifold extends over its cylinder with full ends. -/
theorem exists_cylinder (τ : OrderedTriangulation X) :
    ∃ F : FullEndsTriangulation (BordismB.cylinder X) τ.toTriangulation τ.toTriangulation,
      Δ.family.Triangulates (𝟙 X) τ τ (Δ.bordism F.toBordismTriangulation).toHom := by
  obtain ⟨F⟩ := exists_triangulation_fullEnds (BordismB.cylinder X) τ.isOfClass τ.isOfClass
  exact ⟨F, _, _, F.isFull_toBordismTriangulation, rfl, rfl⟩

/-- Regrouping three parts renumbers their decorated duals as the associator. -/
theorem unionIso_whiskerRight_renameHom (t : OrderedTriangulation X) (u : OrderedTriangulation Y)
    (v : OrderedTriangulation Z)
    (hβ : Set.InjOn (partBarycentre (sumAssocEquiv t.toTriangulation u.toTriangulation
      v.toTriangulation)) (Δ.obj (X := (X ⊗ Y) ⊗ Z) ((t.sum u).sum v)).complex.vertices)
    (hN : (Δ.obj (X := X ⊗ (Y ⊗ Z)) (t.sum (u.sum v))).complex =
      (Δ.obj (X := (X ⊗ Y) ⊗ Z) ((t.sum u).sum v)).complex.map (partBarycentre
        (sumAssocEquiv t.toTriangulation u.toTriangulation v.toTriangulation))) :
    (Δ.unionIso t u).hom ▷ Δ.obj v ≫ (Δ.unionIso (X := X ⊗ Y) (t.sum u) v).hom ≫
        DefectObj.renameHom _ hβ hN =
      (α_ (Δ.obj t) (Δ.obj u) (Δ.obj v)).hom ≫ Δ.obj t ◁ (Δ.unionIso u v).hom ≫
        (Δ.unionIso (Y := Y ⊗ Z) t (u.sum v)).hom := by
  change DefectObj.tensorMor (DefectObj.renameHom _ _ _) (𝟙 _) ≫ DefectObj.renameHom _ _ _ ≫ _ =
    DefectObj.renameHom _ _ _ ≫ DefectObj.tensorMor (𝟙 _) (DefectObj.renameHom _ _ _) ≫
      DefectObj.renameHom _ _ _
  simp only [DefectObj.id_eq_renameHom, DefectObj.tensorMor_renameHom, DefectObj.renameHom_comp]
  refine DefectObj.renameHom_congr fun a _ => ?_
  rcases exists_eq_four_mul_or a with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp [sumBarycentre, Nat.mul_add_div]
  · exact (congrArg (partBarycentre _) (partBarycentre_comp _ _ b)).trans
      ((partBarycentre_comp _ _ b).trans
        (congrArg (partBarycentre · b) (funext fun c => sumAssocEquiv_inlV_inlV c)))
  · exact (congrArg (partBarycentre _) (partBarycentre_comp _ _ b)).trans
      ((partBarycentre_comp _ _ b).trans
        ((congrArg (partBarycentre · b) (funext fun c => sumAssocEquiv_inlV_inrV c)).trans
          (partBarycentre_comp _ _ b).symm))
  · exact (partBarycentre_comp _ _ b).trans
      ((congrArg (partBarycentre · b) (funext fun c => sumAssocEquiv_inrV c)).trans
        (partBarycentre_comp _ _ b).symm)

/-- Some reassociated cylinders triangulate the associator. -/
theorem triangulates_associator (t : OrderedTriangulation X) (u : OrderedTriangulation Y)
    (v : OrderedTriangulation Z) :
    ∃ c d e, Δ.family.Triangulates (𝟙 X) t t c ∧ Δ.family.Triangulates (𝟙 Y) u u d ∧
      Δ.family.Triangulates (𝟙 Z) v v e ∧
      Δ.family.Triangulates (α_ X Y Z).hom ((t.sum u).sum v) (t.sum (u.sum v))
      ((Δ.unionIso (X := X ⊗ Y) (t.sum u) v).inv ≫ (Δ.unionIso t u).inv ▷ Δ.obj v ≫
        (α_ (Δ.obj t) (Δ.obj u) (Δ.obj v)).hom ≫ (c ⊗ₘ (d ⊗ₘ e)) ≫
          Δ.obj t ◁ (Δ.unionIso u v).hom ≫ (Δ.unionIso (Y := Y ⊗ Z) t (u.sum v)).hom) := by
  obtain ⟨F, hF⟩ := Δ.exists_cylinder t
  obtain ⟨G, hG⟩ := Δ.exists_cylinder u
  obtain ⟨H, hH⟩ := Δ.exists_cylinder v
  refine ⟨_, _, _, hF, hG, hH, _, _,
    (F.associator G H).isFull_toBordismTriangulation (τ₁ := (t.sum u).sum v)
      (τ₂ := t.sum (u.sum v)), mk_associator X Y Z, ?_⟩
  refine (Δ.toHom_relabelOut (X := (X ⊗ Y) ⊗ Z) (Y := (X ⊗ Y) ⊗ Z) (P := X ⊗ (Y ⊗ Z))
    (τ₁ := (t.sum u).sum v) (τ₂ := (t.sum u).sum v) (τ₃ := t.sum (u.sum v))
    ((F.sum G).sum H) _ _ _ _ fun _ _ h => h).trans ?_
  refine (congrArg (· ≫ _) ((Δ.toHom_sum (X := X ⊗ Y) (Y := X ⊗ Y) (τ₁ := t.sum u)
    (τ₂ := t.sum u) (F.sum G) H).trans
      (congrArg (fun x => _ ≫ (x ⊗ₘ _) ≫ _) (Δ.toHom_sum F G)))).trans ?_
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) (tensorHom_comp_comp_eq _ _ _ _ _ _ _ _ _
    (Δ.unionIso_whiskerRight_renameHom t u v _ _))

/-- The ordered triangulation of the empty manifold, without vertices. -/
abbrev unitState : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)) :=
  haveI : IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier := inferInstance
  EmptyModel.triangulation (BordismB.ClosedOrientedManifold.empty m)

/-- The dual of the empty manifold is the unit. -/
abbrev unitIso : 𝟙_ (DefectObj D) ≅ Δ.obj (unitState (m := m)) :=
  eqToIso (Δ.unitObj_eq _)

/-- The identity triangulates the cylinder on the empty manifold. -/
theorem triangulates_unit :
    Δ.family.Triangulates (𝟙 _) unitState unitState (𝟙 (Δ.obj (unitState (m := m)))) := by
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier := inferInstance
  exact ⟨_, EmptyModel.cylinder (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m)),
    ⟨fun _ hs => hs.elim, fun _ hs => hs.elim, fun a => a.elim0, fun a => a.elim0⟩, rfl,
    Δ.toHom_eq_id_of_isEmpty _⟩

/-- A vertex of a decorated dual is its own renumbering along the identity. -/
theorem partBarycentre_eq_self {τ : OrderedTriangulation X} {v : ℕ}
    (hv : v ∈ (Δ.obj τ).complex.vertices) :
    partBarycentre (id : Fin τ.toTriangulation.numVertices → _) v = v := by
  rw [show (Δ.obj τ).complex = _ from Δ.obj_complex τ] at hv
  rw [partBarycentre, Finset.image_id]
  exact (mem_faces_of_mem_vertices_dualComplex hv).2.1

/-- Some cylinder beside the empty state triangulates the left unitor. -/
theorem triangulates_leftUnitor (t : OrderedTriangulation X) :
    ∃ c, Δ.family.Triangulates (𝟙 X) t t c ∧
      Δ.family.Triangulates (λ_ X).hom (unitState.sum t) t
      ((Δ.unionIso unitState t).inv ≫ Δ.unitIso.inv ▷ Δ.obj t ≫ (λ_ (Δ.obj t)).hom ≫ c) := by
  obtain ⟨F, hF⟩ := Δ.exists_cylinder t
  obtain ⟨F₀, hF₀⟩ := Δ.exists_cylinder (unitState (m := m))
  have hid : (Δ.bordism F₀.toBordismTriangulation).toHom = 𝟙 _ := by
    have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold m)).carrier :=
      inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier)
    have : IsEmpty (BordismB.cylinder (𝟙_ (BordismB.ClosedOrientedManifold m))).carrier :=
      EmptyModel.isEmpty_cylinder m
    exact Δ.toHom_eq_id_of_isEmpty _
  refine ⟨_, hF, _, _, (F₀.leftUnitor F).isFull_toBordismTriangulation (τ₁ := unitState.sum t)
    (τ₂ := t), mk_leftUnitor X, ?_⟩
  refine (Δ.toHom_relabelOut (X := 𝟙_ _ ⊗ X) (Y := 𝟙_ _ ⊗ X) (P := X)
    (τ₁ := unitState.sum t) (τ₂ := unitState.sum t) (τ₃ := t)
    (F₀.sum F) _ _ _ _ strictMono_inrV).trans ?_
  rw [Δ.toHom_sum F₀ F, hid]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [id_tensorHom]
  refine (congrArg (_ ≫ ·) ((DefectObj.renameHom_comp _ _ _ _).trans
    (renameHom_eq_leftUnitor (Δ.unitObj_eq _) _ _ fun v hv => ?_))).trans
    ((whisker_exchange_assoc _ _ _).trans (congrArg (_ ≫ ·) (leftUnitor_naturality _)))
  refine (congrArg (partBarycentre _) (sumBarycentre_two_mul_add_one _ _ v)).trans
    ((partBarycentre_comp _ _ v).trans
      ((congrArg (partBarycentre · v) (funext fun a => ?_)).trans
        (Δ.partBarycentre_eq_self hv)))
  exact Equiv.symm_apply_apply _ a

/-- Some cylinder beside the empty state triangulates the right unitor. -/
theorem triangulates_rightUnitor (t : OrderedTriangulation X) :
    ∃ c, Δ.family.Triangulates (𝟙 X) t t c ∧
      Δ.family.Triangulates (ρ_ X).hom (t.sum unitState) t
      ((Δ.unionIso t unitState).inv ≫ Δ.obj t ◁ Δ.unitIso.inv ≫ (ρ_ (Δ.obj t)).hom ≫ c) := by
  obtain ⟨F, hF⟩ := Δ.exists_cylinder t
  obtain ⟨F₀, hF₀⟩ := Δ.exists_cylinder (unitState (m := m))
  have hid : (Δ.bordism F₀.toBordismTriangulation).toHom = 𝟙 _ := by
    have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold m)).carrier :=
      inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier)
    have : IsEmpty (BordismB.cylinder (𝟙_ (BordismB.ClosedOrientedManifold m))).carrier :=
      EmptyModel.isEmpty_cylinder m
    exact Δ.toHom_eq_id_of_isEmpty _
  refine ⟨_, hF, _, _, (F.rightUnitor F₀).isFull_toBordismTriangulation (τ₁ := t.sum unitState)
    (τ₂ := t), mk_rightUnitor X, ?_⟩
  refine (Δ.toHom_relabelOut (X := X ⊗ 𝟙_ _) (Y := X ⊗ 𝟙_ _) (P := X)
    (τ₁ := t.sum unitState) (τ₂ := t.sum unitState) (τ₃ := t)
    (F.sum F₀) _ _ _ _ strictMono_inlV).trans ?_
  rw [Δ.toHom_sum F F₀, hid]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [tensorHom_id]
  refine (congrArg (_ ≫ ·) ((DefectObj.renameHom_comp _ _ _ _).trans
    (renameHom_eq_rightUnitor (Δ.unitObj_eq _) _ _ fun v hv => ?_))).trans
    ((whisker_exchange_assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (rightUnitor_naturality _)))
  refine (congrArg (partBarycentre _) (sumBarycentre_two_mul _ _ v)).trans
    ((partBarycentre_comp _ _ v).trans
      ((congrArg (partBarycentre · v) (funext fun a => ?_)).trans
        (Δ.partBarycentre_eq_self hv)))
  exact Equiv.symm_apply_apply _ a

end OrbifoldLabels.Decoration

end DefectTQFT

end
