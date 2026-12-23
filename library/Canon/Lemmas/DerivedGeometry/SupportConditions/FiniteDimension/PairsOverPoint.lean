/-
Simplices with one further point, over pairs of points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Push
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Stabiliser

/-!
# Simplices of the stabiliser seen from a further point

For a finite set `T` let `pairs U T` be the ring of simplices on `T` and one further point whose
objects on `T` all equal a given one, with the further point congruent to it over the invariants.
At the empty set it is the ring of pairs of points. It is the extension of the stabiliser along
the inclusion of `T`, and adding a point to `T` is a base change from the pairs of points.
-/

open CategoryTheory Limits Opposite

universe u

namespace DerivedGeometry.SupportConditions

open FintypeCat CommRingCat NerveModule

variable (U : FintypeCat.{0} ⥤ CommRingCat.{u})

/-- Functions on objects with the same pullback to source and target. -/
def invariantSet : Set (U.obj point) :=
  {k | (U.map (vertex (0 : of (Fin 2)))).hom k = (U.map (vertex (1 : of (Fin 2)))).hom k}

/-- The vertices of `T`, and the invariants at the further point. -/
def pairsRelations (T : FintypeCat.{0}) : Set (U.obj ((appendRight T).obj point) × U.obj point) :=
  (Set.range fun p : T × U.obj point ↦
      ((U.map (vertex p.1 ≫ inrHom point T)).hom p.2, p.2)) ∪
    (fun k ↦ ((U.map (inlHom point T)).hom k, k)) '' invariantSet U

/-- Transition maps preserve the relations. -/
theorem map_mem_pairsRelations {S T : FintypeCat.{0}} (f : S ⟶ T) :
    ∀ p ∈ pairsRelations U S, ((U.map (appendMap f point)).hom p.1,
      (𝟙 (U.obj point) : U.obj point ⟶ _) p.2) ∈ pairsRelations U T := by
  rintro _ (⟨⟨s, a⟩, rfl⟩ | ⟨k, hk, rfl⟩)
  · exact Or.inl ⟨(f s, a),
      Prod.ext (congr($(U.map_comp (vertex s ≫ inrHom point S) (appendMap f point)) a)) rfl⟩
  · exact Or.inr ⟨k, hk,
      Prod.ext (congr($(U.map_comp (inlHom point S) (appendMap f point)) k)) rfl⟩

/-- Simplices of the stabiliser with a further point. -/
noncomputable def pairs : FintypeCat.{0} ⥤ CommRingCat.{u} where
  obj T := agree (pairsRelations U T)
  map f := agreeMap (U.map (appendMap f point)) (𝟙 _) (map_mem_pairsRelations U f)
  map_id T := by
    refine agree_hom_ext ?_ (by simp [agreeInr_map])
    rw [agreeInl_map, show appendMap (𝟙 T) point = 𝟙 _ from FintypeCat.hom_ext _ _ fun x ↦ by
      cases x <;> rfl, U.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp f g := by
    refine agree_hom_ext ?_ (by simp [agreeInr_map, agreeInr_map_assoc])
    rw [agreeInl_map, agreeInl_map_assoc, agreeInl_map, ← Category.assoc, ← U.map_comp,
      show appendMap (f ≫ g) point = appendMap f point ≫ appendMap g point from
        FintypeCat.hom_ext _ _ fun x ↦ by cases x <;> rfl]

/-- Restriction to simplices of the stabiliser with a further point. -/
noncomputable def pairsProj (T : FintypeCat.{0}) :
    U.obj ((appendRight T).obj point) ⟶ (pairs U).obj T :=
  agreeInl (pairsRelations U T)

/-- Functions on the common object. -/
noncomputable def pairsObject (T : FintypeCat.{0}) : U.obj point ⟶ (pairs U).obj T :=
  agreeInr (pairsRelations U T)

/-- The restriction is natural. -/
theorem pairsProj_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    pairsProj U S ≫ (pairs U).map f = U.map (appendMap f point) ≫ pairsProj U T :=
  agreeInl_map (U.map (appendMap f point)) (𝟙 _) (map_mem_pairsRelations U f)

/-- The common object does not change along maps. -/
theorem pairsObject_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    pairsObject U S ≫ (pairs U).map f = pairsObject U T :=
  (agreeInr_map (U.map (appendMap f point)) (𝟙 _) (map_mem_pairsRelations U f)).trans
    (Category.id_comp _)

/-- The further point, as a map from functions on objects. -/
noncomputable def pairsPoint (T : FintypeCat.{0}) : U.obj point ⟶ (pairs U).obj T :=
  U.map (inlHom point T) ≫ pairsProj U T

/-- The further point does not change along maps. -/
theorem pairsPoint_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    pairsPoint U S ≫ (pairs U).map f = pairsPoint U T := by
  rw [pairsPoint, Category.assoc, pairsProj_map, ← Category.assoc, ← U.map_comp]
  rfl

/-- The vertices in `T` are the common object. -/
theorem map_vertex_pairsProj {T : FintypeCat.{0}} (t : T) :
    U.map (vertex t ≫ inrHom point T) ≫ pairsProj U T = pairsObject U T := by
  ext a
  exact agreeInl_eq_agreeInr (S := pairsRelations U T) (Or.inl ⟨(t, a), rfl⟩)

/-- The further point and the common object agree on invariants. -/
theorem pairsPoint_apply_of_mem (T : FintypeCat.{0}) {k : U.obj point} (hk : k ∈ invariantSet U) :
    pairsPoint U T k = pairsObject U T k :=
  agreeInl_eq_agreeInr (S := pairsRelations U T) (Or.inr ⟨k, hk, rfl⟩)

/-- Maps out of `pairs` agreeing on simplices and on the common object are equal. -/
theorem pairs_hom_ext {T : FintypeCat.{0}} {C : CommRingCat.{u}} {f g : (pairs U).obj T ⟶ C}
    (hl : pairsProj U T ≫ f = pairsProj U T ≫ g)
    (hr : pairsObject U T ≫ f = pairsObject U T ≫ g) : f = g :=
  agree_hom_ext hl hr

/-- A map out of `pairs`, from one of simplices and one of objects. -/
noncomputable def pairsDesc {T : FintypeCat.{0}} {C : CommRingCat.{u}}
    (f : U.obj ((appendRight T).obj point) ⟶ C) (g : U.obj point ⟶ C)
    (h : ∀ t, U.map (vertex t ≫ inrHom point T) ≫ f = g)
    (hk : ∀ k ∈ invariantSet U, f ((U.map (inlHom point T)).hom k) = g k) :
    (pairs U).obj T ⟶ C :=
  agreeDesc f g fun _ hp ↦ by
    rcases hp with ⟨⟨t, a⟩, rfl⟩ | ⟨k, hk', rfl⟩
    · exact congr($(h t) a)
    · exact hk k hk'

/-- The restriction to simplices of a map out of `pairs`. -/
theorem pairsProj_desc {T : FintypeCat.{0}} {C : CommRingCat.{u}}
    (f : U.obj ((appendRight T).obj point) ⟶ C) (g : U.obj point ⟶ C)
    (h : ∀ t, U.map (vertex t ≫ inrHom point T) ≫ f = g)
    (hk : ∀ k ∈ invariantSet U, f ((U.map (inlHom point T)).hom k) = g k) :
    pairsProj U T ≫ pairsDesc U f g h hk = f :=
  agreeInl_desc _ _ _

/-- The restriction to the common object of a map out of `pairs`. -/
theorem pairsObject_desc {T : FintypeCat.{0}} {C : CommRingCat.{u}}
    (f : U.obj ((appendRight T).obj point) ⟶ C) (g : U.obj point ⟶ C)
    (h : ∀ t, U.map (vertex t ≫ inrHom point T) ≫ f = g)
    (hk : ∀ k ∈ invariantSet U, f ((U.map (inlHom point T)).hom k) = g k) :
    pairsObject U T ≫ pairsDesc U f g h hk = g :=
  agreeInr_desc _ _ _

/-- With a point in `T` the further point agrees with that point on invariants. -/
theorem map_inlHom_eq_of_mem {T : FintypeCat.{0}} (t : T) {k : U.obj point}
    (hk : k ∈ invariantSet U) :
    (U.map (inlHom point T)).hom k = (U.map (vertex t ≫ inrHom point T)).hom k := by
  let g : of (Fin 2) ⟶ (appendRight T).obj point := homMk ![Sum.inl PUnit.unit, Sum.inr t]
  have h₀ : vertex (0 : of (Fin 2)) ≫ g = inlHom point T :=
    FintypeCat.hom_ext _ _ fun _ ↦ rfl
  have h₁ : vertex (1 : of (Fin 2)) ≫ g = vertex t ≫ inrHom point T :=
    FintypeCat.hom_ext _ _ fun _ ↦ rfl
  rw [← h₀, ← h₁, U.map_comp, U.map_comp]
  exact congrArg (U.map g).hom hk

/-- The stabiliser inside the simplices with a further point. -/
noncomputable def stabiliserToPairs (T : FintypeCat.{0}) :
    (stabiliser U).obj T ⟶ (pairs U).obj T :=
  stabiliserDesc U (U.map (inrHom point T) ≫ pairsProj U T) (pairsObject U T) fun t ↦ by
    rw [← Category.assoc, ← U.map_comp, map_vertex_pairsProj]

/-- The inclusion of the stabiliser on arrows. -/
theorem stabiliserProj_toPairs (T : FintypeCat.{0}) :
    (stabiliserProj U).app T ≫ stabiliserToPairs U T =
      U.map (inrHom point T) ≫ pairsProj U T :=
  stabiliserProj_desc U _ _ _

/-- The inclusion of the stabiliser on the common object. -/
theorem stabiliserObject_toPairs (T : FintypeCat.{0}) :
    stabiliserObject U T ≫ stabiliserToPairs U T = pairsObject U T :=
  stabiliserObject_desc U _ _ _

/-- The inclusion of the stabiliser is natural. -/
theorem stabiliserToPairs_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    stabiliserToPairs U S ≫ (pairs U).map f =
      (stabiliser U).map f ≫ stabiliserToPairs U T := by
  refine stabiliser_hom_ext U ?_ ?_
  · rw [reassoc_of% stabiliserProj_toPairs U S, pairsProj_map,
      ← (stabiliserProj U).naturality_assoc,
      stabiliserProj_toPairs, ← Category.assoc, ← U.map_comp, ← Category.assoc, ← U.map_comp]
    rfl
  · rw [reassoc_of% stabiliserObject_toPairs U S, pairsObject_map,
      reassoc_of% stabiliserObject_map U f, stabiliserObject_toPairs]

/-- With a point in `T`, `pairs` is the extension of the stabiliser along the inclusion of `T`. -/
theorem isPushout_pairsProj {T : FintypeCat.{0}} (t : T) :
    IsPushout (U.map (inrHom point T)) ((stabiliserProj U).app T) (pairsProj U T)
      (stabiliserToPairs U T) := by
  refine ⟨⟨(stabiliserProj_toPairs U T).symm⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_) (fun c m hl hr ↦ ?_)⟩⟩
  · have h : ∀ t', U.map (vertex t' ≫ inrHom point T) ≫ c.inl =
        stabiliserObject U T ≫ c.inr := fun t' ↦ by
      rw [U.map_comp, Category.assoc, c.condition, reassoc_of% map_vertex_stabiliserProj U t']
    exact pairsDesc U c.inl (stabiliserObject U T ≫ c.inr) h fun k hk ↦
      (congrArg c.inl.hom (map_inlHom_eq_of_mem U t hk)).trans congr($(h t) k)
  · exact pairsProj_desc U _ _ _ _
  · refine stabiliser_hom_ext U ?_ ?_
    · rw [reassoc_of% stabiliserProj_toPairs U T, pairsProj_desc, c.condition]
    · rw [reassoc_of% stabiliserObject_toPairs U T, pairsObject_desc]
  · refine pairs_hom_ext U (hl.trans (pairsProj_desc U _ _ _ _).symm) ?_
    rw [pairsObject_desc, ← stabiliserObject_toPairs, Category.assoc, hr]

/-- The map from the empty set. -/
abbrev emptyTo (T : FintypeCat.{0}) : of PEmpty.{1} ⟶ T :=
  homMk PEmpty.elim

/-- Maps from the empty set compose to maps from the empty set. -/
theorem emptyTo_comp {S T : FintypeCat.{0}} (f : S ⟶ T) : emptyTo S ≫ f = emptyTo T :=
  FintypeCat.hom_ext _ _ fun x ↦ x.elim

variable {U}

/-- Arrows glue to one more vertex seen from the further point. -/
theorem IsGroupoidNerve.isPushout_appendMap (hU : IsGroupoidNerve U) (T : FintypeCat.{0}) :
    IsPushout (U.map (inlHom point T)) (U.map (inlHom point point))
      (U.map (appendMap (inlHom T point) point)) (U.map (appendMap (inrHom T point) point)) := by
  let e : (appendRight point).obj ((appendRight T).obj point) ≅
      (appendRight ((appendRight point).obj T)).obj point :=
    FintypeCat.equivEquivIso (Equiv.sumAssoc _ _ _)
  have hv : vertex (S := (appendRight T).obj point) (Sum.inl PUnit.unit) = inlHom point T :=
    FintypeCat.hom_ext _ _ fun _ ↦ rfl
  refine (hU.isPushout ((appendRight T).obj point) point (Sum.inl PUnit.unit)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (U.mapIso e) ?_ ?_ ?_ ?_
  · simp [hv]
  · simp
  · simp only [Functor.mapIso_hom, Iso.refl_hom, Category.id_comp, ← U.map_comp]
    exact congrArg U.map (FintypeCat.hom_ext _ _ fun x ↦ by rcases x with x | x <;> rfl)
  · simp only [Functor.mapIso_hom, Iso.refl_hom, Category.id_comp, ← U.map_comp]
    exact congrArg U.map (FintypeCat.hom_ext _ _ fun x ↦ by rcases x with x | x <;> rfl)

/-- Adding a point is a base change from the pairs of points. -/
theorem IsGroupoidNerve.isPushout_pairs (hU : IsGroupoidNerve U) (T : FintypeCat.{0}) :
    IsPushout ((pairs U).map (emptyTo T)) ((pairs U).map (emptyTo point))
      ((pairs U).map (inlHom T point)) ((pairs U).map (inrHom T point)) := by
  have hsq : (pairs U).map (emptyTo T) ≫ (pairs U).map (inlHom T point) =
      (pairs U).map (emptyTo point) ≫ (pairs U).map (inrHom T point) := by
    rw [← Functor.map_comp, ← Functor.map_comp, emptyTo_comp, emptyTo_comp]
  have hP := hU.isPushout_appendMap T
  refine ⟨⟨hsq⟩, ⟨PushoutCocone.IsColimit.mk _ (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    (fun c m hl hr ↦ ?_)⟩⟩
  · have hx : pairsPoint U T ≫ c.inl = pairsPoint U point ≫ c.inr := by
      rw [← pairsPoint_map U (emptyTo T), ← pairsPoint_map U (emptyTo point), Category.assoc,
        Category.assoc, c.condition]
    have hσ : pairsObject U T ≫ c.inl = pairsObject U point ≫ c.inr := by
      rw [← pairsObject_map U (emptyTo T), ← pairsObject_map U (emptyTo point), Category.assoc,
        Category.assoc, c.condition]
    let d := hP.desc (pairsProj U T ≫ c.inl) (pairsProj U point ≫ c.inr)
      (by simpa only [pairsPoint, Category.assoc] using hx)
    have hinl : U.map (appendMap (inlHom T point) point) ≫ d = pairsProj U T ≫ c.inl :=
      hP.inl_desc _ _ _
    have hinr : U.map (appendMap (inrHom T point) point) ≫ d = pairsProj U point ≫ c.inr :=
      hP.inr_desc _ _ _
    refine pairsDesc U d (pairsObject U T ≫ c.inl) (fun z ↦ ?_) (fun k hk ↦ ?_)
    · rcases z with t | t
      · rw [show vertex (S := (appendRight point).obj T) (Sum.inl t) ≫ inrHom point _ =
            (vertex t ≫ inrHom point T) ≫ appendMap (inlHom T point) point from rfl,
          U.map_comp, Category.assoc, hinl, reassoc_of% map_vertex_pairsProj U t]
      · rw [show vertex (S := (appendRight point).obj T) (Sum.inr t) ≫ inrHom point _ =
            (vertex t ≫ inrHom point point) ≫ appendMap (inrHom T point) point from rfl,
          U.map_comp, Category.assoc, hinr, reassoc_of% map_vertex_pairsProj U t, hσ]
    · have h : U.map (inlHom point ((appendRight point).obj T)) ≫ d = pairsPoint U T ≫ c.inl := by
        rw [show inlHom point ((appendRight point).obj T) =
            inlHom point T ≫ appendMap (inlHom T point) point from rfl,
          U.map_comp, Category.assoc, hinl, pairsPoint, Category.assoc]
      exact congr($h k).trans (congrArg c.inl.hom (pairsPoint_apply_of_mem U T hk))
  · refine pairs_hom_ext U ?_ ?_
    · rw [reassoc_of% pairsProj_map U (inlHom T point), pairsProj_desc, hP.inl_desc]
    · rw [reassoc_of% pairsObject_map U (inlHom T point), pairsObject_desc]
  · refine pairs_hom_ext U ?_ ?_
    · rw [reassoc_of% pairsProj_map U (inrHom T point), pairsProj_desc, hP.inr_desc]
    · rw [reassoc_of% pairsObject_map U (inrHom T point), pairsObject_desc,
        ← pairsObject_map U (emptyTo T), ← pairsObject_map U (emptyTo point), Category.assoc,
        Category.assoc, c.condition]
  · refine pairs_hom_ext U (hP.hom_ext ?_ ?_) ?_
    · rw [← reassoc_of% pairsProj_map U (inlHom T point), hl, pairsProj_desc, hP.inl_desc]
    · rw [← reassoc_of% pairsProj_map U (inrHom T point), hr, pairsProj_desc, hP.inr_desc]
    · rw [pairsObject_desc, ← pairsObject_map U (inlHom T point), Category.assoc, hl]

end DerivedGeometry.SupportConditions
