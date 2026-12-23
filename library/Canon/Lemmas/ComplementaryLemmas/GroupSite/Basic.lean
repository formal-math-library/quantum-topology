import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Morphism
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.SingleObj

/-!
# A v-site with one space and a group of automorphisms

For a group `G`, `ComplementaryLemmas.GroupSite.data G` is the v-site with a single affinoid space: a
point `X` with `Hom(X, X) = G`. Every presheaf is a v-sheaf, and a presheaf is a set with an action
of `G`. For finite `G` the sets with a transitive action are the spatial v-sheaves. The one-point
set is one of them, and it is no diamond unless `G` is trivial, since `X × X` is a union of several
copies of `X`.
-/

universe u v

open CategoryTheory Opposite Limits Topology

namespace ComplementaryLemmas.GroupSite

open AlgebraicGeometry.Perfectoid

/-- A map `e : I → A × B` is an isomorphism if every pair of sections comes from exactly one section
of `I`. -/
theorem isIso_of_bijective_pair {C : Type u} [Category.{v} C] {I A B : Cᵒᵖ ⥤ Type v} (e : I ⟶ A ⨯ B)
    (h : ∀ S, Function.Bijective fun x : I.obj S =>
      ((e ≫ prod.fst).app S x, (e ≫ prod.snd).app S x)) : IsIso e := by
  rw [NatTrans.isIso_iff_isIso_app]
  let p : A ⨯ B ⟶ A := prod.fst
  let q : A ⨯ B ⟶ B := prod.snd
  refine fun S => (isIso_iff_bijective _).2 ⟨fun x y hxy => (h S).1 (Prod.ext
    (congrArg (p.app S) hxy) (congrArg (q.app S) hxy)), fun z => ?_⟩
  obtain ⟨x, hx⟩ := (h S).2 (p.app S z, q.app S z)
  refine ⟨x, yonedaEquiv.symm.injective (prod.hom_ext (yonedaEquiv.injective ?_)
    (yonedaEquiv.injective ?_))⟩
  · rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg (·.1) hx
  · rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg (·.2) hx

/-- If `U` has exactly one section everywhere and `I → A` is an isomorphism, then
`I ×_A (U × W) → W` is an isomorphism. -/
theorem isIso_pullback_snd_prod_snd {C : Type u} [Category.{v} C] {I A U W : Cᵒᵖ ⥤ Type v}
    (hU : ∀ S, Nonempty (Unique (U.obj S))) (e : I ⟶ A) [IsIso e] (k : U ⨯ W ⟶ A) :
    IsIso (pullback.snd e k ≫ prod.snd) := by
  have hU' {F : Cᵒᵖ ⥤ Type v} (a b : F ⟶ U) : a = b := by
    ext S x
    obtain ⟨u⟩ := hU S
    exact (u.uniq _).trans (u.uniq _).symm
  let q : W ⟶ U :=
    { app S := TypeCat.ofHom fun _ => (hU S).some.default
      naturality S S' g := ConcreteCategory.hom_ext _ _ fun _ => (((hU S').some).uniq _).symm }
  have : IsIso (prod.snd : U ⨯ W ⟶ W) := ⟨prod.lift q (𝟙 _), prod.hom_ext (hU' _ _) (by
    rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]), prod.lift_snd _ _⟩
  infer_instance

variable (G : Type) [Group G]

/-- The stack with one object and one isomorphism over the space `X`. -/
def pointStack : (SingleObj G)ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- The v-site with one space `X`, an affinoid with one point, and `Hom(X, X) = G`. -/
def data : PerfdData.{0, 0, 0} (SingleObj G) where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := by
    simpa using (IsOpenEmbedding.id : IsOpenEmbedding (id : PUnit → PUnit))
  compactSpace _ := inferInstanceAs (CompactSpace PUnit)
  exists_point {X Y Z} f g x y _ := ⟨X, x, 𝟙 X, f ≫ inv g, by simp, rfl, rfl⟩

variable {G}

/-- Every v-covering sieve is the maximal sieve. -/
theorem eq_top {Y : SingleObj G} {S : Sieve Y} (hS : S ∈ (data G).vTopology Y) : S = ⊤ := by
  have hle : (data G).vTopology ≤ ⊥ := by
    rw [PerfdData.vTopology, Precoverage.toGrothendieck_eq_sInf]
    refine sInf_le fun Y R hR => ?_
    obtain ⟨Z, f, hf⟩ : ∃ (Z : SingleObj G) (f : Z ⟶ Y), R f := by
      rcases hR with ⟨-, h⟩ | ⟨Z, f, rfl, -⟩
      · obtain ⟨Z, f, hf, -⟩ := h PUnit.unit
        exact ⟨Z, f, hf⟩
      · exact ⟨Z, f, ⟨⟩⟩
    rw [GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top]
    exact ⟨Z, inv f, f, hf, IsIso.inv_hom_id f⟩
  exact GrothendieckTopology.bot_covering.1 (hle Y hS)

/-- Every presheaf is a v-sheaf. -/
theorem isSheaf (F : (SingleObj G)ᵒᵖ ⥤ Type) : Presheaf.IsSheaf (data G).vTopology F :=
  (isSheaf_iff_isSheaf_of_type _ _).2 fun _ _ hS => by
    rw [eq_top hS]
    exact Presieve.isSheafFor_top F

/-- A family of sections `sᵢ ∈ F(Xᵢ)` covers `F` iff every section of `F` is the pullback of some
`sᵢ`. -/
theorem jointlyCovers_iff {F : (SingleObj G)ᵒᵖ ⥤ Type} {ι : Type} (X : ι → SingleObj G)
    (s : ∀ i, F.obj (op (X i))) : (data G).JointlyCovers F X s ↔
      ∀ (T : SingleObj G) (x : F.obj (op T)), ∃ (i : ι) (h : T ⟶ X i), F.map h.op (s i) = x := by
  refine forall₂_congr fun T x => ⟨fun hx => ?_, fun ⟨i, h, hi⟩ => ?_⟩
  · obtain ⟨W, a, g, ⟨i, h, hi⟩, hag⟩ := Sieve.id_mem_iff_eq_top.2 (eq_top hx)
    refine ⟨i, a ≫ h, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hi, ← Functor.map_comp_apply, ← op_comp, hag, op_id,
      Functor.map_id_apply]
  · convert (data G).vTopology.top_mem T
    rw [← Sieve.id_mem_iff_eq_top]
    exact Sieve.le_generate _ _ _ ⟨i, h, by rw [hi, op_id, Functor.map_id_apply]⟩

/-- For finite `G`, a presheaf is quasicompact iff it has finitely many sections. -/
theorem isQuasiCompact_iff [Finite G] (F : (SingleObj G)ᵒᵖ ⥤ Type) :
    (data G).IsQuasiCompact F ↔ Finite (F.obj (op (SingleObj.star G))) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h (F.obj (op (SingleObj.star G))) (fun _ => SingleObj.star G) id
      ((jointlyCovers_iff _ _).2 fun T x => ⟨x, 𝟙 T, F.map_id_apply (op T) x⟩)
    have : Finite (SingleObj.star G ⟶ SingleObj.star G) := inferInstanceAs (Finite G)
    refine Finite.of_surjective (fun a : t × (SingleObj.star G ⟶ SingleObj.star G) =>
      F.map a.2.op a.1.1) fun x => ?_
    obtain ⟨i, h, hi⟩ := (jointlyCovers_iff _ _).1 ht _ x
    exact ⟨(i, h), hi⟩
  · intro _ ι X s h
    rw [jointlyCovers_iff] at h
    choose i h hi using h (SingleObj.star G)
    have : Fintype (F.obj (op (SingleObj.star G))) := Fintype.ofFinite _
    classical
    exact ⟨Finset.univ.image i, (jointlyCovers_iff _ _).2 fun T x =>
      ⟨⟨i x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, h x, hi x⟩⟩

/-- For finite `G`, a set with a transitive action of `G` is a spatial v-sheaf. -/
theorem isSpatial [Finite G] {F : (SingleObj G)ᵒᵖ ⥤ Type} (e : yoneda.obj (SingleObj.star G) ⟶ F)
    (he : ∀ T, Function.Surjective (e.app T)) : (data G).IsSpatial F := by
  have hfin : ∀ K : Subfunctor F, (data G).IsQuasiCompact K.toFunctor := fun K => by
    have : Finite ((yoneda.obj (SingleObj.star G)).obj (op (SingleObj.star G))) :=
      inferInstanceAs (Finite G)
    have : Finite (F.obj (op (SingleObj.star G))) := Finite.of_surjective _ (he _)
    exact (isQuasiCompact_iff _).2 (inferInstanceAs (Finite (K.obj _)))
  have : Subsingleton ((data G).UnderlyingSpace e) := ⟨fun a b => by
    induction a using Quot.ind; induction b using Quot.ind; rfl⟩
  refine ⟨isSheaf F, ?_, fun H K a b hH hK => ?_, _, e,
    Presheaf.isLocallySurjective_of_surjective _ e he,
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun u _ => Subsingleton.set_cases isOpen_empty isOpen_univ u)
      fun q u hq _ => ⟨Set.univ, ⟨⊤, fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => by simp⟩,
        hfin _, ?_⟩, trivial, (Subsingleton.eq_univ_of_nonempty ⟨q, hq⟩).ge⟩⟩
  · have : Finite ((yoneda.obj (SingleObj.star G)).obj (op (SingleObj.star G))) :=
      inferInstanceAs (Finite G)
    exact (isQuasiCompact_iff _).2 (Finite.of_surjective _ (he _))
  · rw [isQuasiCompact_iff] at hH hK ⊢
    exact Finite.of_equiv _ (pullbackObjIso a b _ ≪≫ Types.pullbackIsoPullback _ _).toEquiv.symm
  · refine (Set.eq_univ_of_forall fun q => ?_).symm
    induction q using Quot.ind
    exact ⟨PUnit.unit, ⟨SingleObj.star G, PUnit.unit, 𝟙 _, rfl, trivial⟩, rfl⟩

/-- For finite `G`, a set with a transitive action of `G` is a locally spatial v-sheaf. -/
theorem isLocallySpatial [Finite G] {F : (SingleObj G)ᵒᵖ ⥤ Type}
    (e : yoneda.obj (SingleObj.star G) ⟶ F) (he : ∀ T, Function.Surjective (e.app T)) :
    (data G).IsLocallySpatial F := by
  refine ⟨isSheaf F, {⊤}, ?_, ?_⟩
  · rintro K rfl
    exact ⟨fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => by simp⟩,
      isSpatial (e ≫ Subfunctor.lift (𝟙 F) (by simp)) fun T x => by
        obtain ⟨g, hg⟩ := he T x.1
        exact ⟨g, Subtype.ext hg⟩⟩
  · rw [sSup_singleton]
    exact top_le_iff.1 (Subfunctor.le_sheafify _ _)

/-- For finite `G`, an isomorphism of sets with a transitive action of `G` is a closed immersion. -/
theorem isClosedImmersion [Finite G] {F F' : (SingleObj G)ᵒᵖ ⥤ Type} (g : F ⟶ F') [IsIso g]
    (e : yoneda.obj (SingleObj.star G) ⟶ F) (he : ∀ T, Function.Surjective (e.app T)) :
    (data G).IsClosedImmersion g := by
  have hsub : ∀ {K : (SingleObj G)ᵒᵖ ⥤ Type} (k : yoneda.obj (SingleObj.star G) ⟶ K),
      Subsingleton ((data G).UnderlyingSpace k) := fun k => ⟨fun a b => by
    induction a using Quot.ind; induction b using Quot.ind; rfl⟩
  have hg : ∀ T, Function.Bijective (g.app T) := fun T => (isIso_iff_bijective _).1 inferInstance
  have := hsub e
  have := hsub (e ≫ g)
  refine ⟨fun X s _ => ?_, fun T => (hg T).1, _, e, _, e ≫ g,
    Presheaf.isLocallySurjective_of_surjective _ e he,
    Presheaf.isLocallySurjective_of_surjective _ _ fun T => (hg T).2.comp (he T),
    fun _ => Quot.mk _ PUnit.unit, fun _ _ _ _ _ => Subsingleton.elim _ _,
    .of_subsingleton _, ?_⟩
  · have : Finite ((yoneda.obj X).obj (op (SingleObj.star G))) := inferInstanceAs (Finite G)
    exact (isQuasiCompact_iff _).2 (Finite.of_injective ((pullback.snd g s).app _)
      ((isIso_iff_bijective _).1 inferInstance).1)
  · exact Subsingleton.set_cases (p := IsClosed) isClosed_empty isClosed_univ _

end ComplementaryLemmas.GroupSite
