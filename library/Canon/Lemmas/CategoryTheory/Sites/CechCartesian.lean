import Canon.Lemmas.CategoryTheory.Sites.CartesianSheaf
import Canon.Lemmas.CategoryTheory.Sites.CechDescent
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Cartesian sheaves on a Čech nerve

Let `Y` be a presheaf of nonempty sets on a site. A sheaf of modules on the Čech nerve of `Y` that
is compatible with inverse images comes from a sheaf on the site that is compatible with inverse
images.

## Main results

* `CategoryTheory.CechSite.exists_isCartesian`
-/

universe w t v u

open CategoryTheory Opposite

namespace CategoryTheory.CechSite

variable {C : Type u} [Category.{v} C] {Y : Cᵒᵖ ⥤ Type w} {J : GrothendieckTopology C}
  {P Q Q' : CechSite Y}

section Glue

/-- The map to the restriction of the target of a morphism of simplices. -/
def toRestrict (f : P ⟶ Q) : P ⟶ Q.restrict f.base :=
  ⟨f.face, 𝟙 _, fun j ↦ congr($(Y.map_id _) _).trans (f.map_vertex j)⟩

theorem toRestrict_restrictMap (f : P ⟶ Q) : toRestrict f ≫ Q.restrictMap f.base = f :=
  hom_ext (Category.id_comp _) (Category.id_comp _)

variable {G : (CechSite Y)ᵒᵖ ⥤ Type*} (hG : Presieve.IsSheaf (topology Y J) G) {S : Sieve Q.base}
  (hS : S ∈ J Q.base)

include hG hS

/-- Sections of a sheaf over a simplex agree, if they agree after restriction. -/
theorem ext_restrict {s s' : G.obj (op Q)} (h : ∀ {c : C} (v : c ⟶ Q.base), S v →
    G.map (Q.restrictMap v).op s = G.map (Q.restrictMap v).op s') : s = s' :=
  (hG.isSeparated (S.functorPullback (proj Y)) hS).ext fun P f hf ↦ by
    rw [← toRestrict_restrictMap f, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg _ (h _ hf)

/-- Sections of a sheaf over restrictions of a simplex come from a section over the simplex, if they
are compatible. -/
theorem exists_restrict (x : ∀ {c : C} (v : c ⟶ Q.base), S v → G.obj (op (Q.restrict v)))
    (hx : ∀ {c d : C} (v : c ⟶ Q.base) (w : d ⟶ c) (hv : S v),
      G.map (Q.restrictComp v w).op (x v hv) = x (w ≫ v) (S.downward_closed hv w)) :
    ∃ s : G.obj (op Q), ∀ {c : C} (v : c ⟶ Q.base) (hv : S v),
      G.map (Q.restrictMap v).op s = x v hv := by
  obtain ⟨s, hs, -⟩ := hG (S.functorPullback (proj Y)) hS
    (fun P f hf ↦ G.map (toRestrict f).op (x f.base hf)) <| by
      refine (Presieve.compatible_iff_sieveCompatible _).2 fun P P' f g hf ↦ ?_
      change G.map (toRestrict (g ≫ f)).op (x (g.base ≫ f.base) _) = _
      rw [← hx f.base g.base hf, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      refine congr(G.map $(?_) (x f.base hf))
      exact congrArg Quiver.Hom.op (hom_ext (Category.id_comp _)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  refine ⟨s, fun v hv ↦ (hs (Q.restrictMap v) hv).trans ?_⟩
  exact congr($(G.map_id _) _)

end Glue

variable {R : Type t} [Ring R] {W : MorphismProperty C}

variable (Y W) in
/-- The morphisms in one dimension that lie over a morphism in a class. -/
def vertical : MorphismProperty (CechSite Y) := fun _ _ f ↦ IsIso f.face ∧ W f.base

/-- Let a simplex lie over another one in the same dimension. A morphism to the second simplex lifts
to the first one, if the morphism of the objects does. -/
noncomputable def lift (f : P ⟶ Q) (b : Q' ⟶ Q) (hb : IsIso b.face) (u : P.base ⟶ Q'.base)
    (h : u ≫ b.base = f.base) : P ⟶ Q' where
  face := inv b.face ≫ f.face
  base := u
  map_vertex j := by
    let i := (inv b.face : Q'.dim ⟶ Q.dim).toOrderHom j
    have h₁ : b.face.toOrderHom i = j := congr(($(IsIso.inv_hom_id b.face)).toOrderHom j)
    refine Eq.trans ?_ (f.map_vertex i)
    rw [← h, op_comp, Functor.map_comp_apply]
    exact congrArg (Y.map u.op) (h₁ ▸ (b.map_vertex i).symm)

theorem lift_comp (f : P ⟶ Q) (b : Q' ⟶ Q) (hb : IsIso b.face) (u : P.base ⟶ Q'.base)
    (h : u ≫ b.base = f.base) : lift f b hb u h ≫ b = f :=
  hom_ext (IsIso.hom_inv_id_assoc b.face f.face) h

/-- Morphisms to a simplex that lies over another one in the same dimension are equal, if they are
equal over the other one and on objects. -/
theorem hom_ext_of_comp {f g : P ⟶ Q'} (b : Q' ⟶ Q) (hb : IsIso b.face) (h : f ≫ b = g ≫ b)
    (h' : f.base = g.base) : f = g :=
  hom_ext ((cancel_epi b.face).1 congr(($h).face)) h'

/-- The map between the restrictions of the source and the target of a morphism of simplices. -/
def restrictHom (f : P ⟶ Q) {c : C} {u : c ⟶ P.base} {v : c ⟶ Q.base} (h : u ≫ f.base = v) :
    P.restrict u ⟶ Q.restrict v where
  face := f.face
  base := 𝟙 c
  map_vertex j := by
    subst h
    exact (mapRestrict f u).map_vertex j

theorem restrictHom_lift (f : P ⟶ Q) (b : Q' ⟶ Q) (hb : IsIso b.face)
    {c : C} {u : c ⟶ P.base} {v : c ⟶ Q.base} (h : u ≫ f.base = v) (g : P.restrict u ⟶ Q')
    (e : P.restrictMap u ≫ f = g ≫ b) (h' : g.base ≫ b.base = v) :
    restrictHom f h ≫ lift (Q.restrictMap v) b hb g.base h' = g := by
  refine hom_ext_of_comp b hb ((Category.assoc _ _ _).trans ((congrArg (restrictHom f h ≫ ·)
    (lift_comp (Q.restrictMap v) b hb g.base h')).trans (Eq.trans ?_ e))) (Category.id_comp _)
  exact hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans h.symm)

/-- The simplicial maps of a sheaf on the Čech nerve are isomorphisms, if the sheaf is compatible
with inverse images. -/
theorem isCartesian_of_vertical {M : Sheaf (topology Y J) (ModuleCat.{t} R)}
    (hM : Presheaf.IsCartesian (topology Y J) (vertical Y W) M.obj) : IsCartesian M.obj := by
  have hM' : Presieve.IsSheaf (topology Y J) (M.obj ⋙ forget (ModuleCat.{t} R)) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget (ModuleCat.{t} R))).obj M).property
  have comp {P Q Q' : CechSite Y} (f : P ⟶ Q) (g : Q ⟶ Q') (s : M.obj.obj (op Q')) :
      M.obj.map f.op (M.obj.map g.op s) = M.obj.map (f ≫ g).op s :=
    (M.obj.map_comp_apply g.op f.op s).symm
  have inj {P Q : CechSite Y} (f : P ⟶ Q) (hf : IsIso f.base) (s : M.obj.obj (op Q))
      (hs : M.obj.map f.op s = 0) : s = 0 := by
    have hS := J.pullback_stable (inv f.base : Q.base ⟶ P.base) (hM.vanishingSieve_mem f s hs)
    refine ext_restrict hM' hS fun {c} v ⟨Q', b, g, hb, e, h⟩ ↦ ?_
    have h' : g.base ≫ b.base = v := by
      refine congr(($e).base).symm.trans ?_
      exact (Category.assoc v (inv f.base) f.base).trans
        ((congrArg (v ≫ ·) (IsIso.inv_hom_id f.base)).trans (Category.comp_id v))
    have h₁ := lift_comp (Q.restrictMap v) b hb.1 g.base h'
    have h'' : M.obj.map (Q.restrictMap v).op s = 0 :=
      congr(M.obj.map (Quiver.Hom.op $h₁) s).symm.trans
        ((comp _ _ _).symm.trans ((congrArg _ h).trans (map_zero _)))
    exact h''.trans (map_zero (M.obj.map (Q.restrictMap v).op).hom).symm
  refine ⟨fun {P Q} f hf ↦ (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero _).2 (inj f hf), fun t ↦ ?_⟩⟩
  have hS := J.pullback_stable (inv f.base : Q.base ⟶ P.base) (hM.sectionSieve_mem f t)
  have e {c : C} (v : c ⟶ Q.base) : (v ≫ inv f.base) ≫ f.base = v := by simp
  have key {c : C} (v : c ⟶ Q.base) (hv : Sieve.pullback (inv f.base : Q.base ⟶ P.base)
      (baseSieve (Presheaf.sectionSieve (vertical Y W) M.obj f t)) v) :
      ∃ x : M.obj.obj (op (Q.restrict v)), ∀ (u : c ⟶ P.base) (h : u ≫ f.base = v),
        M.obj.map (restrictHom f h).op x = M.obj.map (P.restrictMap u).op t := by
    obtain ⟨Q', b, g, s, hb, h, h'⟩ := hv
    have h₁ : g.base ≫ b.base = v := congr(($h).base).symm.trans (e v)
    refine ⟨M.obj.map (lift (Q.restrictMap v) b hb.1 g.base h₁).op s, fun u hu ↦ ?_⟩
    obtain rfl : u = v ≫ inv f.base := (IsIso.eq_comp_inv _).2 hu
    exact (comp _ _ _).trans
      (congr(M.obj.map (Quiver.Hom.op $(restrictHom_lift f b hb.1 hu g h h₁)) s).trans
        h'.symm)
  choose x hx using @key
  obtain ⟨s, hs⟩ := exists_restrict hM' hS x fun {c d} v w hv ↦ by
    have h : (w ≫ v ≫ inv f.base) ≫ f.base = w ≫ v := by simp
    refine sub_eq_zero.1 (inj (restrictHom f h) (inferInstanceAs (IsIso (𝟙 d))) _ ?_)
    rw [map_sub, hx, sub_eq_zero]
    have h' : restrictHom f h ≫ Q.restrictComp v w =
        P.restrictComp (v ≫ inv f.base) w ≫ restrictHom f (e v) :=
      hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    refine (comp _ _ _).trans (congr(M.obj.map (Quiver.Hom.op $h') (x v hv)).trans ?_)
    rw [← comp, hx, comp, restrictComp_restrictMap]
  refine ⟨s, ext_restrict hM' (J.pullback_stable f.base hS) fun {c} u hu ↦ ?_⟩
  have h : restrictHom f rfl ≫ Q.restrictMap (u ≫ f.base) = P.restrictMap u ≫ f :=
    hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)
  exact (comp _ _ _).trans (congr(M.obj.map (Quiver.Hom.op $h.symm) s).trans
    ((comp _ _ _).symm.trans ((congrArg _ (hs _ hu)).trans (hx _ hu u rfl))))

/-- A presheaf on the category is compatible with inverse images, if its inverse image on the Čech
nerve is. -/
theorem isCartesian_of_comp_proj [∀ c, Nonempty (Y.obj c)] {K : Cᵒᵖ ⥤ ModuleCat.{t} R}
    (hK : Presheaf.IsCartesian (topology Y J) (vertical Y W) ((proj Y).op ⋙ K)) :
    Presheaf.IsCartesian J W K where
  sectionSieve_mem {p q} f t := by
    let Q : CechSite Y := point (Classical.arbitrary (Y.obj (op q)))
    refine J.superset_covering ?_ (hK.sectionSieve_mem (Q.restrictMap f) t)
    rintro r a ⟨q', b, g, s, hb, e, h⟩
    exact ⟨_, b.base, g.base, s, hb.2, congr(($e).base), h⟩
  vanishingSieve_mem {p q} f s h := by
    let Q : CechSite Y := point (Classical.arbitrary (Y.obj (op q)))
    refine J.superset_covering ?_ (hK.vanishingSieve_mem (Q.restrictMap f) s h)
    rintro r a ⟨q', b, g, hb, e, h⟩
    exact ⟨_, b.base, g.base, hb.2, congr(($e).base), h⟩

/-- A sheaf on the Čech nerve that is compatible with inverse images comes from a sheaf on the site
that is compatible with inverse images. -/
theorem exists_isCartesian [∀ c, Nonempty (Y.obj c)] {M : Sheaf (topology Y J) (ModuleCat.{t} R)}
    (hM : Presheaf.IsCartesian (topology Y J) (vertical Y W) M.obj) :
    ∃ K : Sheaf J (ModuleCat.{t} R), Presheaf.IsCartesian J W K.obj ∧
      Nonempty ((pullbackSheaf Y J _).obj K ≅ M) := by
  obtain ⟨K, ⟨e⟩⟩ := (essImage_pullbackSheaf M).2 (isCartesian_of_vertical hM)
  exact ⟨K, isCartesian_of_comp_proj (hM.of_iso ((sheafToPresheaf _ _).mapIso e).symm), ⟨e⟩⟩

end CategoryTheory.CechSite
