/-
The stabiliser of a groupoid given by its nerve.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Nerve
import Canon.Lemmas.RingTheory.RingAgreement

/-!
# The stabiliser of a groupoid

The stabiliser of a groupoid nerve is the subgroupoid of simplices whose objects are all equal to
one given object. Its value at a finite set is the universal ring with a map from the value of
the nerve and one from functions on objects that agree with all vertices. It is again a nerve as
soon as the objects form a field, and its source and target are equal.
-/

open CategoryTheory Limits Opposite

universe u

namespace DerivedGeometry.SupportConditions

open FintypeCat CommRingCat

variable (U : FintypeCat.{0} ⥤ CommRingCat.{u})

/-- The vertices of a set and the given object. -/
def vertexPairs (T : FintypeCat.{0}) : Set (U.obj T × U.obj point) :=
  Set.range fun p : T × U.obj point ↦ ((U.map (vertex p.1)).hom p.2, p.2)

/-- Transition maps carry vertices to vertices. -/
theorem map_mem_vertexPairs {S T : FintypeCat.{0}} (f : S ⟶ T) :
    ∀ p ∈ vertexPairs U S, ((U.map f).hom p.1, (𝟙 (U.obj point) : U.obj point ⟶ _) p.2) ∈
      vertexPairs U T := by
  rintro _ ⟨⟨s, a⟩, rfl⟩
  exact ⟨(f s, a), Prod.ext (congr($(U.map_comp (vertex s) f) a)) rfl⟩

/-- The nerve of the stabiliser. -/
noncomputable def stabiliser : FintypeCat.{0} ⥤ CommRingCat.{u} where
  obj T := agree (vertexPairs U T)
  map f := agreeMap (U.map f) (𝟙 _) (map_mem_vertexPairs U f)
  map_id T := agree_hom_ext (by simp [agreeInl_map]) (by simp [agreeInr_map])
  map_comp f g := agree_hom_ext (by simp [agreeInl_map, agreeInl_map_assoc])
    (by simp [agreeInr_map, agreeInr_map_assoc])

/-- The inclusion of the stabiliser, on functions. -/
noncomputable def stabiliserProj : U ⟶ stabiliser U where
  app T := agreeInl (vertexPairs U T)
  naturality _ _ f := (agreeInl_map (U.map f) (𝟙 _) (map_mem_vertexPairs U f)).symm

/-- Functions on the common object of a simplex of the stabiliser. -/
noncomputable def stabiliserObject (T : FintypeCat.{0}) : U.obj point ⟶ (stabiliser U).obj T :=
  agreeInr (vertexPairs U T)

/-- The common object does not change along maps. -/
theorem stabiliserObject_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    stabiliserObject U S ≫ (stabiliser U).map f = stabiliserObject U T :=
  (agreeInr_map (U.map f) (𝟙 _) (map_mem_vertexPairs U f)).trans (Category.id_comp _)

/-- Every vertex is the common object. -/
theorem map_vertex_stabiliserProj {T : FintypeCat.{0}} (t : T) :
    U.map (vertex t) ≫ (stabiliserProj U).app T = stabiliserObject U T := by
  ext a
  exact agreeInl_eq_agreeInr (S := vertexPairs U T) ⟨(t, a), rfl⟩

/-- Maps out of the stabiliser agreeing on arrows and on the common object are equal. -/
theorem stabiliser_hom_ext {T : FintypeCat.{0}} {C : CommRingCat.{u}}
    {f g : (stabiliser U).obj T ⟶ C}
    (hl : (stabiliserProj U).app T ≫ f = (stabiliserProj U).app T ≫ g)
    (hr : stabiliserObject U T ≫ f = stabiliserObject U T ≫ g) : f = g :=
  agree_hom_ext hl hr

/-- A map out of the stabiliser, from one of arrows and one of objects agreeing on vertices. -/
noncomputable def stabiliserDesc {T : FintypeCat.{0}} {C : CommRingCat.{u}} (f : U.obj T ⟶ C)
    (g : U.obj point ⟶ C) (h : ∀ t, U.map (vertex t) ≫ f = g) : (stabiliser U).obj T ⟶ C :=
  agreeDesc f g fun _ hp ↦ by
    obtain ⟨⟨t, a⟩, rfl⟩ := hp
    exact congr($(h t) a)

/-- The restriction to arrows of a map out of the stabiliser. -/
theorem stabiliserProj_desc {T : FintypeCat.{0}} {C : CommRingCat.{u}} (f : U.obj T ⟶ C)
    (g : U.obj point ⟶ C) (h : ∀ t, U.map (vertex t) ≫ f = g) :
    (stabiliserProj U).app T ≫ stabiliserDesc U f g h = f :=
  agreeInl_desc _ _ _

/-- The restriction to the common object of a map out of the stabiliser. -/
theorem stabiliserObject_desc {T : FintypeCat.{0}} {C : CommRingCat.{u}} (f : U.obj T ⟶ C)
    (g : U.obj point ⟶ C) (h : ∀ t, U.map (vertex t) ≫ f = g) :
    stabiliserObject U T ≫ stabiliserDesc U f g h = g :=
  agreeInr_desc _ _ _

/-- At one point the common object is that point. -/
theorem stabiliserProj_app_point : (stabiliserProj U).app point = stabiliserObject U point := by
  refine Eq.trans ?_ (map_vertex_stabiliserProj U (PUnit.unit : point))
  rw [show vertex (PUnit.unit : point) = 𝟙 point from FintypeCat.hom_ext _ _ fun _ ↦ rfl,
    U.map_id, Category.id_comp]

/-- The stabiliser has the same objects. -/
instance : IsIso ((stabiliserProj U).app point) := by
  have hv : ∀ t : point, U.map (vertex t) ≫ 𝟙 (U.obj point) = 𝟙 (U.obj point) := fun t ↦ by
    rw [Category.comp_id, show vertex t = 𝟙 point from FintypeCat.hom_ext _ _ fun _ ↦ rfl,
      U.map_id]
  refine ⟨stabiliserDesc U (𝟙 _) (𝟙 _) hv, stabiliserProj_desc U _ _ hv,
    stabiliser_hom_ext U ?_ ?_⟩
  · rw [reassoc_of% stabiliserProj_desc U _ _ hv, Category.comp_id]
  · rw [reassoc_of% stabiliserObject_desc U _ _ hv, Category.comp_id, stabiliserProj_app_point]

/-- The stabiliser has the same objects, as sets. -/
theorem bijective_stabiliserProj_point : Function.Bijective ((stabiliserProj U).app point).hom :=
  ConcreteCategory.bijective_of_isIso ((stabiliserProj U).app point)

/-- The vertices of the stabiliser agree. -/
theorem stabiliser_map_vertex_eq {T : FintypeCat.{0}} (s t : T) :
    (stabiliser U).map (vertex s) = (stabiliser U).map (vertex t) := by
  rw [← cancel_epi ((stabiliserProj U).app point), stabiliserProj_app_point, stabiliserObject_map,
    stabiliserObject_map]

variable {U}

/-- The stabiliser of a nerve whose objects form a field is a nerve. -/
theorem IsGroupoidNerve.stabiliser (hU : IsGroupoidNerve U) (hL : IsField (U.obj point)) :
    IsGroupoidNerve (SupportConditions.stabiliser U) where
  flat S s := by
    have h : IsField ((SupportConditions.stabiliser U).obj point) :=
      (RingEquiv.ofBijective _ (bijective_stabiliserProj_point U)).symm.toMulEquiv.isField hL
    exact RingHom.Flat.of_isField h _
  isPushout S T s := by
    let p := stabiliserProj U
    let σ := stabiliserObject U
    have hsq : (SupportConditions.stabiliser U).map (vertex s) ≫
          (SupportConditions.stabiliser U).map (inlHom S T) =
        (SupportConditions.stabiliser U).map (inlHom point T) ≫
          (SupportConditions.stabiliser U).map ((appendRight T).map (vertex s)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (SupportConditions.stabiliser U).map (FintypeCat.hom_ext _ _ fun _ ↦ rfl)
    refine ⟨⟨hsq⟩, ⟨PushoutCocone.IsColimit.mk _ (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_)
      (fun c m hl hr ↦ ?_)⟩⟩
    · have hc : U.map (vertex s) ≫ p.app S ≫ c.inl =
          U.map (inlHom point T) ≫ p.app ((appendRight T).obj point) ≫ c.inr := by
        rw [p.naturality_assoc, p.naturality_assoc]
        exact congrArg (p.app point ≫ ·) c.condition
      let d := (hU.isPushout S T s).desc (p.app S ≫ c.inl)
        (p.app ((appendRight T).obj point) ≫ c.inr) hc
      have hg : σ S ≫ c.inl = σ ((appendRight T).obj point) ≫ c.inr := by
        refine (congrArg (· ≫ c.inl) (stabiliserObject_map U (vertex s)).symm).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (σ point ≫ ·) c.condition).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ c.inr) (stabiliserObject_map U (inlHom point T)))
      -- every vertex goes to the common object
      have key : ∀ z : (appendRight T).obj S, U.map (vertex z) ≫ d = σ S ≫ c.inl := by
        intro z
        rcases z with s' | t
        · refine (congrArg (· ≫ d) (U.map_comp (vertex s') (inlHom S T))).trans
            ((Category.assoc _ _ _).trans ((congrArg (U.map (vertex s') ≫ ·)
              ((hU.isPushout S T s).inl_desc _ _ hc)).trans ?_))
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ c.inl) (map_vertex_stabiliserProj U s'))
        · refine (congrArg (· ≫ d) (U.map_comp
            (vertex (S := (appendRight T).obj point) (Sum.inr t))
            ((appendRight T).map (vertex s)))).trans ((Category.assoc _ _ _).trans ((congrArg
              (U.map (vertex (S := (appendRight T).obj point) (Sum.inr t)) ≫ ·)
              ((hU.isPushout S T s).inr_desc _ _ hc)).trans ?_))
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.inr)
            (map_vertex_stabiliserProj U (T := (appendRight T).obj point) (Sum.inr t))).trans
              hg.symm)
      exact stabiliserDesc U d (σ S ≫ c.inl) key
    · refine stabiliser_hom_ext U ?_ ?_
      · refine (p.naturality_assoc _ _).symm.trans ?_
        exact (congrArg (U.map (inlHom S T) ≫ ·) (stabiliserProj_desc U _ _ _)).trans
          ((hU.isPushout S T s).inl_desc _ _ _)
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stabiliserObject_map U (inlHom S T))).trans (stabiliserObject_desc U _ _ _))
    · refine stabiliser_hom_ext U ?_ ?_
      · refine (p.naturality_assoc _ _).symm.trans ?_
        exact (congrArg (U.map ((appendRight T).map (vertex s)) ≫ ·)
          (stabiliserProj_desc U _ _ _)).trans
          ((hU.isPushout S T s).inr_desc _ _ _)
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stabiliserObject_map U ((appendRight T).map (vertex s)))).trans
          ((stabiliserObject_desc U _ _ _).trans ?_))
        refine (congrArg (· ≫ c.inl) (stabiliserObject_map U (vertex s)).symm).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (σ point ≫ ·) c.condition).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ c.inr) (stabiliserObject_map U (inlHom point T)))
    · refine stabiliser_hom_ext U ((hU.isPushout S T s).hom_ext ?_ ?_) ?_
      · refine (p.naturality_assoc _ _).trans ((congrArg (p.app S ≫ ·) hl).trans (Eq.symm ?_))
        exact (congrArg (U.map (inlHom S T) ≫ ·) (stabiliserProj_desc U _ _ _)).trans
          ((hU.isPushout S T s).inl_desc _ _ _)
      · refine (p.naturality_assoc _ _).trans
          ((congrArg (p.app ((appendRight T).obj point) ≫ ·) hr).trans (Eq.symm ?_))
        exact (congrArg (U.map ((appendRight T).map (vertex s)) ≫ ·)
          (stabiliserProj_desc U _ _ _)).trans ((hU.isPushout S T s).inr_desc _ _ _)
      · refine (congrArg (· ≫ m) (stabiliserObject_map U (inlHom S T)).symm).trans ?_
        exact (Category.assoc _ _ _).trans ((congrArg (σ S ≫ ·) hl).trans
          (stabiliserObject_desc U _ _ _).symm)

/-- Functions generating arrows over both end points generate the stabiliser. -/
theorem stabiliser_closure_eq_top {d : ℕ} (w : Fin d → U.obj (of (Fin 2)))
    (hgen : Subring.closure (Set.range (U.map (vertex (0 : of (Fin 2)))).hom ∪
      Set.range (U.map (vertex (1 : of (Fin 2)))).hom ∪ Set.range w) = ⊤) :
    Subring.closure (Set.range ((stabiliser U).map (vertex (0 : of (Fin 2)))).hom ∪
      Set.range fun i ↦ ((stabiliserProj U).app (of (Fin 2))).hom (w i)) = ⊤ := by
  let C := Subring.closure (Set.range ((stabiliser U).map (vertex (0 : of (Fin 2)))).hom ∪
      Set.range fun i ↦ ((stabiliserProj U).app (of (Fin 2))).hom (w i))
  have hobj : ∀ a, stabiliserObject U (of (Fin 2)) a ∈ C := fun a ↦ Subring.subset_closure
    (Or.inl ⟨stabiliserObject U point a,
      congr($(stabiliserObject_map U (vertex (0 : of (Fin 2)))) a)⟩)
  have hvert : ∀ (t : of (Fin 2)) a,
      ((stabiliserProj U).app (of (Fin 2))).hom ((U.map (vertex t)).hom a) ∈ C := fun t a ↦ by
    have h := congr($(map_vertex_stabiliserProj U t) a)
    exact (congrArg (· ∈ C) h).mpr (hobj a)
  refine eq_top_iff.2 (agree_closure_eq_top.ge.trans (Subring.closure_le.2 ?_))
  rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
  · refine (Subring.closure_le (t := C.comap ((stabiliserProj U).app (of (Fin 2))).hom)).2 ?_
      (hgen.ge (Subring.mem_top x))
    rintro _ ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
    · exact hvert _ a
    · exact hvert _ a
    · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  · exact hobj a

end DerivedGeometry.SupportConditions
