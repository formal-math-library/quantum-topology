import Canon.Lemmas.CategoryTheory.Sites.CechSite

/-!
# Descent for sheaves on a Čech nerve

Let `Y` be a presheaf of nonempty sets on a site. A sheaf on the Čech nerve of `Y` comes from a
sheaf on the site, if its simplicial maps are isomorphisms.

## Main results

* `CategoryTheory.CechSite.essImage_pullbackSheaf`
-/

universe w v u v' u'

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.CechSite

variable {C : Type u} [Category.{v} C] {Y : Cᵒᵖ ⥤ Type w}

/-- A point of the presheaf, as a simplex of dimension zero. -/
def point {c : C} (t : Y.obj (op c)) : CechSite Y := ⟨⦋0⦌, c, fun _ ↦ t⟩

/-- Two points of the presheaf, as a simplex of dimension one. -/
def edge {c : C} (s t : Y.obj (op c)) : CechSite Y := ⟨⦋1⦌, c, ![s, t]⟩

/-- Three points of the presheaf, as a simplex of dimension two. -/
def triangle {c : C} (r s t : Y.obj (op c)) : CechSite Y := ⟨⦋2⦌, c, ![r, s, t]⟩

/-- The restriction of a point along the identity. -/
theorem map_id_apply {c : C} (t : Y.obj (op c)) : Y.map (𝟙 c).op t = t :=
  congr($(Y.map_id _) t)

section

variable (P : CechSite Y)

/-- The morphism from a simplex to a vertex. -/
def toPoint (i : Fin (P.dim.len + 1)) {c : C} (u : P.base ⟶ c) {t : Y.obj (op c)}
    (h : Y.map u.op t = P.vertex i) : P ⟶ point t :=
  ⟨SimplexCategory.const _ _ i, u, fun _ ↦ h⟩

/-- The morphism from a simplex to an edge. -/
def toEdge {i j : Fin (P.dim.len + 1)} (hij : i ≤ j) {c : C} (u : P.base ⟶ c) {s t : Y.obj (op c)}
    (h : Y.map u.op s = P.vertex i) (h' : Y.map u.op t = P.vertex j) : P ⟶ edge s t :=
  ⟨SimplexCategory.mkOfLe i j hij, u, fun a ↦ by fin_cases a <;> assumption⟩

/-- The morphism from an edge to its second vertex. -/
def edgeTarget {c : C} (s t : Y.obj (op c)) : edge s t ⟶ point t :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 c, fun _ ↦ map_id_apply t⟩

/-- The morphism from an edge to its first vertex. -/
def edgeSource {c d : C} (u : c ⟶ d) (s : Y.obj (op d)) (t : Y.obj (op c)) :
    edge (Y.map u.op s) t ⟶ point s :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, u, fun _ ↦ rfl⟩

end

variable {D : Type u'} [Category.{v'} D] (K : (CechSite Y)ᵒᵖ ⥤ D)

/-- A presheaf on a Čech nerve is cartesian, if its simplicial maps are isomorphisms. -/
class IsCartesian : Prop where
  isIso_map {P Q : CechSite Y} (f : P ⟶ Q) (hf : IsIso f.base) : IsIso (K.map f.op)

section Transport

variable [IsCartesian K]

instance {c : C} (s t : Y.obj (op c)) : IsIso (K.map (edgeTarget s t).op) :=
  IsCartesian.isIso_map _ (inferInstanceAs (IsIso (𝟙 c)))

/-- The values of a cartesian presheaf at a vertex and at the simplex are the same. -/
theorem cancel_toPoint {P : CechSite Y} {i : Fin (P.dim.len + 1)} {c : C} {u : P.base ⟶ c}
    (hu : IsIso u) {t : Y.obj (op c)} (h : Y.map u.op t = P.vertex i) {A : D}
    {f g : A ⟶ K.obj (op (point t))}
    (hfg : f ≫ K.map (P.toPoint i u h).op = g ≫ K.map (P.toPoint i u h).op) : f = g :=
  have : IsIso (K.map (P.toPoint i u h).op) := IsCartesian.isIso_map _ hu
  (cancel_mono _).1 hfg

/-- The map between the values of a cartesian presheaf at two points. -/
noncomputable def transport {c d : C} (u : c ⟶ d) (s : Y.obj (op d)) (t : Y.obj (op c)) :
    K.obj (op (point s)) ⟶ K.obj (op (point t)) :=
  K.map (edgeSource u s t).op ≫ inv (K.map (edgeTarget (Y.map u.op s) t).op)

/-- The map to the value at a simplex from that at a vertex, by way of another vertex. -/
theorem map_toPoint_eq {P : CechSite Y} {i j : Fin (P.dim.len + 1)} (hij : i ≤ j) {c d : C}
    (v : P.base ⟶ c) (u : c ⟶ d) {w : P.base ⟶ d} (hw : v ≫ u = w) {s : Y.obj (op d)}
    {t : Y.obj (op c)} (h : Y.map w.op s = P.vertex i) (h' : Y.map v.op t = P.vertex j) :
    K.map (P.toPoint i w h).op = transport K u s t ≫ K.map (P.toPoint j v h').op := by
  subst hw
  let e : P ⟶ edge (Y.map u.op s) t :=
    P.toEdge hij v (congr($(Y.map_comp u.op v.op) s).symm.trans h) h'
  have h₁ : e ≫ edgeSource u s t = P.toPoint i (v ≫ u) h :=
    hom_ext (SimplexCategory.Hom.ext_zero_left _ _) rfl
  have h₂ : e ≫ edgeTarget _ t = P.toPoint j v h' :=
    hom_ext (SimplexCategory.Hom.ext_zero_left _ _) (Category.comp_id _)
  rw [← h₁, ← h₂, op_comp, op_comp, K.map_comp, K.map_comp, transport, Category.assoc,
    IsIso.inv_hom_id_assoc]

/-- The map from the value at a point to itself. -/
theorem transport_id {c : C} (t : Y.obj (op c)) : transport K (𝟙 c) t t = 𝟙 _ :=
  cancel_toPoint K (P := point t) (i := (0 : Fin 1)) (inferInstanceAs (IsIso (𝟙 c)))
    (map_id_apply t) ((map_toPoint_eq K (P := point t) (i := (0 : Fin 1)) le_rfl (𝟙 c) (𝟙 c)
      (Category.comp_id _) (map_id_apply t) (map_id_apply t)).symm.trans (Category.id_comp _).symm)

/-- The maps between the values at points are compatible with compositions. -/
theorem transport_comp {b c d : C} (v : b ⟶ c) (u : c ⟶ d) (s : Y.obj (op d)) (t : Y.obj (op c))
    (r : Y.obj (op b)) : transport K u s t ≫ transport K v t r = transport K (v ≫ u) s r := by
  let P : CechSite Y := triangle (Y.map (v ≫ u).op s) (Y.map v.op t) r
  have h₁ := map_toPoint_eq K (P := P) (show (0 : Fin 3) ≤ (1 : Fin 3) by decide) v u rfl
    (s := s) (t := t) rfl rfl
  have h₂ := map_toPoint_eq K (P := P) (show (1 : Fin 3) ≤ (2 : Fin 3) by decide) (𝟙 b) v
    (Category.id_comp _) (s := t) (t := r) rfl (map_id_apply r)
  have h₃ := map_toPoint_eq K (P := P) (show (0 : Fin 3) ≤ (2 : Fin 3) by decide) (𝟙 b)
    (v ≫ u) (Category.id_comp _) (s := s) (t := r) rfl (map_id_apply r)
  exact cancel_toPoint K (P := P) (i := (2 : Fin 3)) (inferInstanceAs (IsIso (𝟙 b)))
    (map_id_apply r) ((Category.assoc _ _ _).trans
      ((congrArg (transport K u s t ≫ ·) h₂.symm).trans (h₁.symm.trans h₃)))

variable [∀ c, Nonempty (Y.obj c)]

/-- The presheaf on the category that belongs to a cartesian presheaf on the Čech nerve: its value
at an object is the value at one of the points over it. -/
noncomputable def descend : Cᵒᵖ ⥤ D where
  obj c := K.obj (op (point (Classical.arbitrary (Y.obj (op c.unop)))))
  map u := transport K u.unop _ _
  map_id _ := transport_id K _
  map_comp u v := (transport_comp K v.unop u.unop _ _ _).symm

/-- The values of a cartesian presheaf at two points over one object are isomorphic. -/
noncomputable def transportIso {c : C} (s t : Y.obj (op c)) :
    K.obj (op (point s)) ≅ K.obj (op (point t)) where
  hom := transport K (𝟙 c) s t
  inv := transport K (𝟙 c) t s
  hom_inv_id := by rw [transport_comp, Category.comp_id, transport_id]
  inv_hom_id := by rw [transport_comp, Category.comp_id, transport_id]

/-- The value of a cartesian presheaf at a vertex is its value at the simplex. -/
noncomputable def vertexIso (P : CechSite Y) (i : Fin (P.dim.len + 1)) :
    K.obj (op (point (P.vertex i))) ≅ K.obj (op P) :=
  have : IsIso (K.map (P.toPoint i (𝟙 P.base) (map_id_apply _)).op) :=
    IsCartesian.isIso_map _ (inferInstanceAs (IsIso (𝟙 P.base)))
  asIso (K.map (P.toPoint i (𝟙 P.base) (map_id_apply _)).op)

/-- A cartesian presheaf on the Čech nerve comes from a presheaf on the category. -/
noncomputable def descendIso : (proj Y).op ⋙ descend K ≅ K :=
  let t (c : C) : Y.obj (op c) := Classical.arbitrary _
  let b (P : CechSite Y) (i : Fin (P.dim.len + 1)) :
      K.obj (op (point (P.vertex i))) ⟶ K.obj (op P) := (vertexIso K P i).hom
  NatIso.ofComponents (fun P ↦ transportIso K (t _) (P.unop.vertex 0) ≪≫ vertexIso K P.unop 0)
    fun {Q P} f ↦ by
      let i := f.unop.face.toOrderHom 0
      have h₁ : b P.unop 0 = transport K (𝟙 _) _ _ ≫ b P.unop i :=
        map_toPoint_eq K (Fin.zero_le _) _ _ (Category.comp_id _) _ _
      have h₂ : b Q.unop 0 ≫ K.map f = transport K f.unop.base _ _ ≫ b P.unop i := by
        refine (K.map_comp _ _).symm.trans ?_
        have e : f.unop ≫ Q.unop.toPoint 0 (𝟙 _) (map_id_apply _) =
            P.unop.toPoint i f.unop.base (f.unop.map_vertex 0) :=
          hom_ext (SimplexCategory.Hom.ext_zero_left _ _) (Category.comp_id _)
        exact (congrArg (fun f ↦ K.map f.op) e).trans
          (map_toPoint_eq K le_rfl _ _ (Category.id_comp _) _ _)
      have h₃ : transport K f.unop.base (t _) (t _) ≫ transport K (𝟙 _) _ _ ≫
          transport K (𝟙 _) (P.unop.vertex 0) (P.unop.vertex i) =
            transport K (𝟙 _) _ _ ≫ transport K f.unop.base (Q.unop.vertex 0) _ := by
        rw [transport_comp, transport_comp, transport_comp]
        simp
      change transport K f.unop.base (t _) (t _) ≫ transport K (𝟙 _) _ _ ≫ b P.unop 0 =
        (transport K (𝟙 _) _ _ ≫ b Q.unop 0) ≫ K.map f
      rw [h₁, Category.assoc, h₂, reassoc_of% h₃]

end Transport

variable {J : GrothendieckTopology C} [∀ c, Nonempty (Y.obj c)]

/-- A presheaf of sets is a sheaf, if its inverse image on the Čech nerve is a sheaf. -/
theorem isSheaf_of_comp_proj {G : Cᵒᵖ ⥤ Type*}
    (hG : Presieve.IsSheaf (topology Y J) ((proj Y).op ⋙ G)) : Presieve.IsSheaf J G := by
  intro c T hT x hx
  let P : CechSite Y := point (Classical.arbitrary (Y.obj (op c)))
  let T' : Sieve P := Sieve.functorPullback (proj Y) T
  obtain ⟨y, hy, hy'⟩ := hG T' (show baseSieve T' ∈ J c from hT) (fun Q f hf ↦ x f.base hf)
    fun Q₁ Q₂ R f₁ f₂ g₁ g₂ h₁ h₂ e ↦ hx _ _ h₁ h₂ congr(($e).base)
  exact ⟨y, fun d u hu ↦ hy (P.restrictMap u) hu, fun z hz ↦ hy' z fun Q f hf ↦ hz f.base hf⟩

/-- A cartesian sheaf on the Čech nerve comes from a sheaf on the site. -/
theorem isSheaf_descend {K : (CechSite Y)ᵒᵖ ⥤ D} [IsCartesian K]
    (hK : Presheaf.IsSheaf (topology Y J) K) : Presheaf.IsSheaf J (descend K) := fun E ↦
  isSheaf_of_comp_proj ((Presheaf.isSheaf_of_iso_iff (descendIso K)).2 hK E)

/-- The inverse image of the sheaves on a site on a Čech nerve. -/
abbrev pullbackSheaf (Y : Cᵒᵖ ⥤ Type w) (J : GrothendieckTopology C) (D : Type u')
    [Category.{v'} D] : Sheaf J D ⥤ Sheaf (topology Y J) D :=
  (proj Y).sheafPushforwardContinuous D _ _

/-- The simplicial maps of an inverse image are isomorphisms. -/
instance (K : Cᵒᵖ ⥤ D) : IsCartesian ((proj Y).op ⋙ K) where
  isIso_map f _ := inferInstanceAs (IsIso (K.map f.base.op))

/-- **Descent along a Čech nerve.** A sheaf on the Čech nerve of a presheaf of nonempty sets comes
from a sheaf on the site, if its simplicial maps are isomorphisms. -/
theorem essImage_pullbackSheaf (M : Sheaf (topology Y J) D) :
    (pullbackSheaf Y J D).essImage M ↔ IsCartesian M.obj := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨K, ⟨e⟩⟩
    let i : (proj Y).op ⋙ K.obj ≅ M.obj := (sheafToPresheaf _ _).mapIso e
    exact ⟨fun f hf ↦ (NatIso.isIso_map_iff i f.op).1 (IsCartesian.isIso_map f hf)⟩
  · exact ⟨⟨descend M.obj, isSheaf_descend M.property⟩,
      ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso (descendIso M.obj)⟩⟩

end CategoryTheory.CechSite
