import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Extension of functors along a map of groupoids with finite fibres

Let `φ : W ⥤ Y` be a faithful functor of groupoids with finite fibres. Restriction along `φ` of
functors with values in vector spaces has the same left and right adjoint: the products over the
fibres are sums.
-/

open CategoryTheory Limits

universe w

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type w) [Field k] {W Y : Type w} [SmallCategory W] [SmallCategory Y] (φ : W ⥤ Y)

/-- The compatible families of elements of `F` over the fibre of `φ` at `y`. -/
def families (F : W ⥤ ModuleCat.{w} k) (y : Y) :
    Submodule k (∀ w, (y ⟶ φ.obj w) → F.obj w) where
  carrier := {s | ∀ ⦃w w' : W⦄ (u : w ⟶ w') (h : y ⟶ φ.obj w),
    (F.map u).hom (s w h) = s w' (h ≫ φ.map u)}
  add_mem' hs ht _ _ u h := (map_add (F.map u).hom _ _).trans (congrArg₂ _ (hs u h) (ht u h))
  zero_mem' _ _ u _ := map_zero (F.map u).hom
  smul_mem' c _ hs _ _ u h := (map_smul (F.map u).hom c _).trans (congrArg (c • ·) (hs u h))

/-- The right Kan extension, by compatible families. -/
def sections : (W ⥤ ModuleCat.{w} k) ⥤ (Y ⥤ ModuleCat.{w} k) where
  obj F :=
    { obj y := ModuleCat.of k (families k φ F y)
      map a := ModuleCat.ofHom
        { toFun s := ⟨fun w h => s.1 w (a ≫ h), fun w w' u h =>
            (s.2 u _).trans (congrArg (s.1 w') (Category.assoc _ _ _))⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_id y := by
        ext s w h
        exact congrArg (s.1 w) (Category.id_comp h)
      map_comp a b := by
        ext s w h
        exact congrArg (s.1 w) (Category.assoc a b h) }
  map α :=
    { app y := ModuleCat.ofHom
        { toFun s := ⟨fun w h => (α.app w).hom (s.1 w h), fun w w' u h =>
            (congrArg (fun f => f.hom (s.1 w h)) (α.naturality u)).symm.trans
              (congrArg (α.app w').hom (s.2 u h))⟩
          map_add' s t := Subtype.ext (funext fun w => funext fun h => map_add (α.app w).hom _ _)
          map_smul' c s := Subtype.ext (funext fun w => funext fun h =>
            map_smul (α.app w).hom c _) } }

/-- Compatible families are right adjoint to restriction. -/
def sectionsAdj : (Functor.whiskeringLeft W Y (ModuleCat.{w} k)).obj φ ⊣ sections k φ :=
  .mkOfUnitCounit
    { unit :=
        { app G :=
            { app y := ModuleCat.ofHom
                { toFun g := ⟨fun w h => (G.map h).hom g, fun w w' u h =>
                    (congrArg (fun f => f.hom g) (G.map_comp h (φ.map u))).symm⟩
                  map_add' g g' := Subtype.ext (funext fun w => funext fun h =>
                    map_add (G.map h).hom _ _)
                  map_smul' c g := Subtype.ext (funext fun w => funext fun h =>
                    map_smul (G.map h).hom c _) }
              naturality y y' a := by
                ext g
                exact Subtype.ext (funext fun w => funext fun h =>
                  (congrArg (fun f => f.hom g) (G.map_comp a h)).symm) }
          naturality G G' α := by
            ext y g
            exact Subtype.ext (funext fun w => funext fun h =>
              (congrArg (fun f => f.hom g) (α.naturality h)).symm) }
      counit :=
        { app F :=
            { app w := ModuleCat.ofHom
                { toFun s := s.1 w (𝟙 _)
                  map_add' _ _ := rfl
                  map_smul' _ _ := rfl }
              naturality w w' u := by
                ext s
                exact (congrArg (s.1 w') ((Category.comp_id _).trans
                  (Category.id_comp _).symm)).trans (s.2 u (𝟙 _)).symm } }
      left_triangle := by
        ext G w g
        exact congrArg (fun f => f.hom g) (G.map_id (φ.obj w))
      right_triangle := by
        ext F y s
        exact Subtype.ext (funext fun w => funext fun h => congrArg (s.1 w) (Category.comp_id h)) }

section Finite

/-- Two points `y ⟶ φ w` of the fibre are isomorphic when a map `w ⟶ w'` takes one to the other. -/
def fibreSetoid [IsGroupoid W] (y : Y) : Setoid (Σ w, y ⟶ φ.obj w) where
  r p q := ∃ u : p.1 ⟶ q.1, p.2 ≫ φ.map u = q.2
  iseqv :=
    { refl p := ⟨𝟙 _, by rw [φ.map_id, Category.comp_id]⟩
      symm := by
        rintro p q ⟨u, hu⟩
        exact ⟨inv u, by rw [← hu, Category.assoc, ← φ.map_comp, IsIso.hom_inv_id, φ.map_id,
          Category.comp_id]⟩
      trans := by
        rintro p q r ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨u ≫ v, by rw [φ.map_comp, ← Category.assoc, hu, hv]⟩ }

/-- The points of the fibre of `φ` over `y`, up to isomorphism. -/
abbrev Fibre [IsGroupoid W] (y : Y) : Type w := Quotient (fibreSetoid φ y)

open Classical in
/-- The map induced by the arrow `w ⟶ w'` over `h`, or zero if there is none. -/
def transport (F : W ⥤ ModuleCat.{w} k) (w w' : W) (h : φ.obj w ⟶ φ.obj w') :
    F.obj w →ₗ[k] F.obj w' :=
  if e : ∃ u : w ⟶ w', φ.map u = h then (F.map e.choose).hom else 0

variable {k φ}

/-- The map over the image of an arrow `u` is the one induced by `u`. -/
lemma transport_map [φ.Faithful] (F : W ⥤ ModuleCat.{w} k) {w w' : W} (u : w ⟶ w') :
    transport k φ F w w' (φ.map u) = (F.map u).hom := by
  have e : ∃ u' : w ⟶ w', φ.map u' = φ.map u := ⟨u, rfl⟩
  rw [transport, dif_pos e, φ.map_injective e.choose_spec]

/-- The map over `h` is zero if `h` is not the image of an arrow. -/
lemma transport_of_ne (F : W ⥤ ModuleCat.{w} k) {w w' : W} {h : φ.obj w ⟶ φ.obj w'}
    (hne : ∀ u : w ⟶ w', φ.map u ≠ h) : transport k φ F w w' h = 0 :=
  dif_neg fun ⟨u, hu⟩ => hne u hu

variable (k φ) [IsGroupoid W]

/-- The family over the fibre at `φ w` concentrated at `w`. -/
def single [φ.Faithful] (F : W ⥤ ModuleCat.{w} k) (w : W) :
    F.obj w →ₗ[k] families k φ F (φ.obj w) where
  toFun x := ⟨fun w' h => transport k φ F w w' h x, fun w' w'' u h => by
    change (F.map u).hom (transport k φ F w w' h x) = transport k φ F w w'' (h ≫ φ.map u) x
    by_cases e : ∃ v : w ⟶ w', φ.map v = h
    · obtain ⟨v, rfl⟩ := e
      rw [← φ.map_comp, transport_map, transport_map, F.map_comp]
      rfl
    · rw [transport_of_ne F fun v hv => e ⟨v, hv⟩, transport_of_ne F fun v hv => e ⟨v ≫ inv u, by
        rw [φ.map_comp, hv, Category.assoc, ← φ.map_comp, IsIso.hom_inv_id, φ.map_id,
          Category.comp_id]⟩]
      exact map_zero (F.map u).hom⟩
  map_add' x y := Subtype.ext (funext fun w' => funext fun h => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun w' => funext fun h => map_smul _ _ _)

/-- The value at a point of the fibre, moved to `y`. -/
def value [IsGroupoid Y] (G : Y ⥤ ModuleCat.{w} k) (y : Y) (q : Fibre φ y) :
    families k φ (φ ⋙ G) y →ₗ[k] G.obj y where
  toFun s := Quotient.lift (fun p => (G.map (inv p.2)).hom (s.1 p.1 p.2)) (by
    rintro ⟨w, h⟩ ⟨w', h'⟩ ⟨u, hu⟩
    change w ⟶ w' at u
    obtain rfl : h ≫ φ.map u = h' := hu
    change (G.map (inv h)).hom (s.1 w h) =
      (G.map (inv (h ≫ φ.map u))).hom (s.1 w' (h ≫ φ.map u))
    rw [← s.2 u h, IsIso.inv_comp]
    refine congrArg (fun f => f.hom (s.1 w h)) (?_ : G.map (inv h) = G.map (φ.map u) ≫ G.map _)
    rw [← G.map_comp, IsIso.hom_inv_id_assoc]) q
  map_add' s t := by
    obtain ⟨p⟩ := q
    exact map_add (G.map (inv p.2)).hom _ _
  map_smul' c s := by
    obtain ⟨p⟩ := q
    exact map_smul (G.map (inv p.2)).hom c _

variable [IsGroupoid Y]

/-- The fibres over isomorphic objects are in bijection. -/
def fibreEquiv {y y' : Y} (a : y ⟶ y') : Fibre φ y' ≃ Fibre φ y :=
  Quotient.congr
    { toFun p := ⟨p.1, a ≫ p.2⟩
      invFun p := ⟨p.1, inv a ≫ p.2⟩
      left_inv p := by simp
      right_inv p := by simp }
    fun p q => ⟨fun ⟨u, hu⟩ => ⟨u, (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hu)⟩,
      fun ⟨u, hu⟩ => ⟨u, (cancel_epi a).1 ((Category.assoc _ _ _).symm.trans hu)⟩⟩

variable [∀ y, Fintype (Fibre φ y)]

/-- The sum over the fibre of the values of a family. -/
def total (G : Y ⥤ ModuleCat.{w} k) (y : Y) : families k φ (φ ⋙ G) y →ₗ[k] G.obj y :=
  ∑ q : Fibre φ y, value k φ G y q

/-- The sum over the fibre, on a family. -/
lemma total_apply (G : Y ⥤ ModuleCat.{w} k) (y : Y) (s : families k φ (φ ⋙ G) y) :
    total k φ G y s = ∑ q : Fibre φ y, value k φ G y q s :=
  LinearMap.sum_apply _ _ _

/-- The sum over the fibre is natural. -/
lemma total_map (G : Y ⥤ ModuleCat.{w} k) {y y' : Y} (a : y ⟶ y') (s : families k φ (φ ⋙ G) y)
    (t : families k φ (φ ⋙ G) y') (hst : ∀ w h, t.1 w h = s.1 w (a ≫ h)) :
    total k φ G y' t = (G.map a).hom (total k φ G y s) := by
  rw [total_apply, total_apply, map_sum]
  refine Fintype.sum_equiv (fibreEquiv φ a) _ _ fun q => ?_
  obtain ⟨w, h⟩ := q
  refine (congrArg (G.map (inv h)).hom (hst w h)).trans ?_
  refine congrArg (fun f => f.hom (s.1 w (a ≫ h))) (?_ : G.map (inv h) =
    G.map (inv (a ≫ h)) ≫ G.map a)
  rw [← G.map_comp, IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The sum over the fibre of a family concentrated at one point. -/
lemma total_eq (G : Y ⥤ ModuleCat.{w} k) {y : Y} (s : families k φ (φ ⋙ G) y) (w : W)
    (h : y ⟶ φ.obj w) (hs : ∀ w' h', (∀ u : w ⟶ w', h ≫ φ.map u ≠ h') → s.1 w' h' = 0) :
    total k φ G y s = (G.map (inv h)).hom (s.1 w h) := by
  rw [total_apply, Finset.sum_eq_single (Quotient.mk _ ⟨w, h⟩)]
  · rfl
  · rintro ⟨w', h'⟩ - hne
    refine (congrArg (G.map (inv h')).hom (hs w' h' fun u hu => hne ?_)).trans (map_zero _)
    exact Quotient.sound ((fibreSetoid φ y).symm ⟨u, hu⟩)
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- A family is the sum of its restrictions to the points of the fibre. -/
lemma total_single [φ.Faithful] (F : W ⥤ ModuleCat.{w} k) (y : Y) (s : families k φ F y)
    (t : families k φ (φ ⋙ (sections k φ).obj F) y)
    (ht : ∀ w h, t.1 w h = single k φ F w (s.1 w h)) :
    total k φ ((sections k φ).obj F) y t = s := by
  refine Subtype.ext (funext fun w => funext fun h => ?_)
  let ev : families k φ F y →ₗ[k] F.obj w :=
    LinearMap.proj h ∘ₗ LinearMap.proj w ∘ₗ (families k φ F y).subtype
  have h₁ (w' : W) (h' : y ⟶ φ.obj w') :
      ev (value k φ ((sections k φ).obj F) y (Quotient.mk _ ⟨w', h'⟩) t) =
        transport k φ F w' w (inv h' ≫ h) (s.1 w' h') :=
    congrArg (fun x : families k φ F (φ.obj w') => x.1 w (inv h' ≫ h)) (ht w' h')
  refine ((congrArg ev (total_apply k φ _ y t)).trans (map_sum ev _ _)).trans ?_
  rw [Finset.sum_eq_single (Quotient.mk _ ⟨w, h⟩)]
  · rw [h₁, IsIso.inv_hom_id, ← φ.map_id, transport_map, F.map_id]
    rfl
  · rintro ⟨w', h'⟩ - hne
    refine (h₁ w' h').trans ?_
    rw [transport_of_ne F fun u hu => hne (Quotient.sound ⟨u, by rw [hu, IsIso.hom_inv_id_assoc]⟩)]
    rfl
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- Along a faithful functor of groupoids with finite fibres, compatible families are left adjoint
to restriction. -/
def sectionsAdj' [φ.Faithful] :
    sections k φ ⊣ (Functor.whiskeringLeft W Y (ModuleCat.{w} k)).obj φ :=
  .mkOfUnitCounit
    { unit :=
        { app F :=
            { app w := ModuleCat.ofHom (single k φ F w)
              naturality w w' u := by
                ext x
                refine Subtype.ext (funext fun v => funext fun h => ?_)
                change transport k φ F w' v h ((F.map u).hom x) =
                  transport k φ F w v (φ.map u ≫ h) x
                by_cases e : ∃ u' : w' ⟶ v, φ.map u' = h
                · obtain ⟨u', rfl⟩ := e
                  rw [← φ.map_comp, transport_map, transport_map, F.map_comp]
                  rfl
                · rw [transport_of_ne F fun u' hu => e ⟨u', hu⟩, transport_of_ne F fun u' hu =>
                    e ⟨inv u ≫ u', by rw [φ.map_comp, hu, Functor.map_inv, IsIso.inv_hom_id_assoc]⟩]
                  rfl }
          naturality F F' α := by
            ext w x
            refine Subtype.ext (funext fun w' => funext fun h => ?_)
            change transport k φ F' w w' h ((α.app w).hom x) =
              (α.app w').hom (transport k φ F w w' h x)
            by_cases e : ∃ u : w ⟶ w', φ.map u = h
            · obtain ⟨u, rfl⟩ := e
              rw [transport_map, transport_map]
              exact (congrArg (fun f => f.hom x) (α.naturality u)).symm
            · rw [transport_of_ne F fun u hu => e ⟨u, hu⟩, transport_of_ne F' fun u hu => e ⟨u, hu⟩]
              exact (map_zero (α.app w').hom).symm }
      counit :=
        { app G :=
            { app y := ModuleCat.ofHom (total k φ G y)
              naturality y y' a := by
                ext s
                exact total_map k φ G a s _ fun w h => rfl }
          naturality G G' α := by
            ext y s
            refine (total_apply k φ G' y _).trans (.trans ?_
              (congrArg (α.app y).hom (total_apply k φ G y s)).symm)
            rw [map_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            obtain ⟨w, h⟩ := q
            exact (congrArg (fun f => f.hom (s.1 w h)) (α.naturality (inv h))).symm }
      left_triangle := by
        ext F y s
        exact total_single k φ F y s _ fun _ _ => rfl
      right_triangle := by
        ext G w g
        refine (total_eq k φ G (single k φ (φ ⋙ G) w g) w (𝟙 _) fun w' h' hne => ?_).trans ?_
        · exact congrArg (fun f => f g) (transport_of_ne (φ ⋙ G) fun u hu =>
            hne u ((Category.id_comp _).trans hu))
        · change (G.map (inv (𝟙 _))).hom (transport k φ (φ ⋙ G) w w (𝟙 _) g) = g
          rw [IsIso.inv_id, G.map_id, ← φ.map_id, transport_map, CategoryTheory.Functor.map_id]
          rfl }

end Finite

end ComplementaryLemmas.DerivedFunctors
