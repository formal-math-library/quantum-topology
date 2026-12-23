import Canon.Lemmas.ComplementaryLemmas.EtalePush.GeometricFibre
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Partition
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Stalk

/-!
# Sections of inverse images along finite morphisms

Let `G` be the inverse image of an étale sheaf `F` along a finite morphism `q : Y ⟶ X`. Étale
locally on `X`, a section of `G` is the pull-back of sections of `F` on the parts of a finite
partition (`ComplementaryLemmas.exists_partition_eq`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {q : Y ⟶ X} [IsFinite q]
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} {u : F ⟶ (etalePush q).obj G}
    (hu : IsIso
      (((q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).homEquiv F G).symm u))

include hu

/-- Near a geometric point `x` of `V`, a given section of `G` over `V ×_X Y` has at each point over
`x` the same germ as the pull-back of a section of `F`. -/
lemma exists_lift_germ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X}
    {V : X.Etale} (v : (pointSmallEtale x).fiber.obj V)
    (r : G.obj.obj (op (q.etaleBaseChange.obj V))) :
    ∃ (V' : X.Etale) (e : V' ⟶ V) (v' : (pointSmallEtale x).fiber.obj V'),
      (pointSmallEtale x).fiber.map e v' = v ∧ ∀ (y : Spec (.of Ω) ⟶ Y) (h : y ≫ q = x),
        ∃ s : F.obj.obj (op V'), (pointSmallEtale y).toPresheafFiber _ (geomLift h v') G.obj
          (G.obj.map (q.etaleBaseChange.map e).op r) =
            (pointSmallEtale y).toPresheafFiber _ (geomLift h v') G.obj (u.hom.app (op V') s) := by
  cases nonempty_fintype {y : Spec (.of Ω) ⟶ Y // y ≫ q = x}
  classical
  choose f hf using fun y : {y : Spec (.of Ω) ⟶ Y // y ≫ q = x} ↦
    (bijective_stalkPullback hu y.2).2 ((pointSmallEtale y.1).toPresheafFiber _
      (geomLift y.2 v) G.obj r)
  choose Z z s hs using fun y ↦ (pointSmallEtale x).toPresheafFiber_jointly_surjective (f y)
  obtain ⟨⟨V', v'⟩, h⟩ := IsCofiltered.inf_objs_exists (C := (pointSmallEtale x).fiber.Elements)
    (insert ⟨V, v⟩ (Finset.univ.image fun y ↦ ⟨Z y, z y⟩))
  obtain ⟨e, he⟩ := h (Finset.mem_insert_self _ _)
  refine ⟨V', e, v', he, fun y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := h (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨y, hy⟩ : {y // y ≫ q = x}))))
  refine ⟨F.obj.map a.op (s ⟨y, hy⟩), ?_⟩
  have h1 := ConcreteCategory.congr_hom (toPresheafFiber_stalkPullback u hy V' v')
    (F.obj.map a.op (s ⟨y, hy⟩))
  refine Eq.trans ?_ h1
  refine ((pointSmallEtale y).toPresheafFiber_w_apply (q.etaleBaseChange.map e)
    (geomLift hy v') G.obj r).trans ?_
  rw [map_geomLift]
  refine (congrArg (fun w ↦ (pointSmallEtale y).toPresheafFiber _ (geomLift hy w) G.obj r)
    he).trans ((hf ⟨y, hy⟩).symm.trans (congrArg (stalkPullback u hy) ?_))
  refine (hs ⟨y, hy⟩).symm.trans (Eq.trans ?_
    ((pointSmallEtale x).toPresheafFiber_w_apply a v' F.obj (s ⟨y, hy⟩)).symm)
  exact congrArg (fun w ↦ (pointSmallEtale x).toPresheafFiber _ w F.obj (s ⟨y, hy⟩)) ha.symm

/-- Let `G` be the inverse image of `F` along the finite morphism `q : Y ⟶ X`. Near every point of
`V` there is an étale `V`-scheme `V'` such that a given section of `G` over `V ×_X Y` is the
pull-back of sections of `F` over `V'` on the parts of a finite partition of `V' ×_X Y`. -/
theorem exists_partition_eq (V : X.Etale) (r : G.obj.obj (op (q.etaleBaseChange.obj V)))
    (v : V.left) :
    ∃ (V' : X.Etale) (e : V' ⟶ V) (ι : Type u) (_ : Finite ι)
      (W : ι → (q.etaleBaseChange.obj V').left.Opens) (s : ι → F.obj.obj (op V')),
      v ∈ Set.range e.left ∧ ⨆ i, W i = ⊤ ∧ Pairwise (Function.onFun Disjoint W) ∧
        ∀ i, G.obj.map (etaleOpen.ι _ (W i)).op (G.obj.map (q.etaleBaseChange.map e).op r) =
          G.obj.map (etaleOpen.ι _ (W i)).op (u.hom.app (op V') (s i)) := by
  obtain ⟨Ω, _, _, w, rfl⟩ := exists_geometricPoint v
  let x : Spec (.of Ω) ⟶ X := w ≫ V.hom
  obtain ⟨V₁, e₁, v₁, he₁, H⟩ := exists_lift_germ hu (x := x) (V := V) (Over.homMk w rfl) r
  let r₁ := G.obj.map (q.etaleBaseChange.map e₁).op r
  let S : Sieve (q.etaleBaseChange.obj V₁) :=
    { arrows Z g := ∃ s : F.obj.obj (op V₁),
        G.obj.map g.op r₁ = G.obj.map g.op (u.hom.app (op V₁) s)
      downward_closed := by
        rintro Z Z' g ⟨s, hs⟩ g'
        refine ⟨s, ?_⟩
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hs] }
  let C : Set (q.etaleBaseChange.obj V₁).left := {z | ∃ Z g, S (Y := Z) g ∧ z ∈ Set.range g.left}ᶜ
  have hC : IsClosed C := isClosed_compl_iff.2 <| isOpen_iff_forall_mem_open.2 <| by
    rintro z ⟨Z, g, hg, hz⟩
    exact ⟨_, fun z' hz' ↦ ⟨Z, g, hg, hz'⟩, g.left.isOpenMap.isOpen_range, hz⟩
  let r' : (q.etaleBaseChange.obj V₁).left ⟶ V₁.left := pullback.fst V₁.hom q
  have : IsFinite r' := MorphismProperty.pullback_fst V₁.hom q ‹_›
  let v₁' : Spec (.of Ω) ⟶ V₁.left := v₁.left
  have ha : v₁' default ∉ r' '' C := by
    rintro ⟨z, hz, hza⟩
    obtain ⟨y, hy, rfl⟩ := exists_lift_apply_eq v₁' z hza
    have hy : y ≫ q = x := hy.symm.trans (Over.w v₁)
    obtain ⟨s, hs⟩ := H _ hy
    obtain ⟨Z, g, z', hz', hs'⟩ := ((pointSmallEtale _).toPresheafFiber_eq_iff' _ _ _ _).1 hs
    refine hz ⟨Z, g, ⟨s, hs'⟩, z'.left (default : Spec (.of Ω)), ?_⟩
    exact congrArg (fun k ↦ k.left (default : Spec (.of Ω))) hz'
  let V₂ : X.Etale := etaleOpen V₁ ⟨(r' '' C)ᶜ, (r'.isClosedMap _ hC).isOpen_compl⟩
  let i : V₂ ⟶ V₁ := etaleOpen.ι V₁ _
  have hS : S.pullback (q.etaleBaseChange.map i) ∈ Y.smallEtaleTopology _ := by
    refine (mem_smallEtaleTopology_iff _).2 fun z ↦ ?_
    let j := (q.etaleBaseChange.map i).left
    have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (Opens.ι _))
    have : IsOpenImmersion j := MorphismProperty.of_isPullback
      (isPullback_etaleBaseChange_map q i).flip this
    have hz : j z ∉ C := fun hz ↦ (pullback.fst V₂.hom q z).2
      ⟨_, hz, congrArg (fun k ↦ k z) (isPullback_etaleBaseChange_map q i).w⟩
    obtain ⟨Z, g, hg, t, ht⟩ := not_not.1 hz
    let k : (etaleOpen Z (g.left ⁻¹ᵁ j.opensRange)).left ⟶ (q.etaleBaseChange.obj V₂).left :=
      IsOpenImmersion.lift j (Opens.ι _ ≫ g.left) (by
        rintro _ ⟨a, rfl⟩
        exact a.2)
    have hk : k ≫ j = Opens.ι _ ≫ g.left := IsOpenImmersion.lift_fac _ _ _
    let k' : etaleOpen Z (g.left ⁻¹ᵁ j.opensRange) ⟶ q.etaleBaseChange.obj V₂ :=
      MorphismProperty.Over.homMk k
        ((congrArg (k ≫ ·) (MorphismProperty.Over.w (q.etaleBaseChange.map i))).symm.trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (q.etaleBaseChange.obj V₁).hom) hk).trans ((Category.assoc _ _ _).trans
              (congrArg (Opens.ι (g.left ⁻¹ᵁ j.opensRange) ≫ ·) (MorphismProperty.Over.w g))))))
    have hk' : k' ≫ q.etaleBaseChange.map i = etaleOpen.ι Z _ ≫ g :=
      MorphismProperty.Over.Hom.ext hk
    refine ⟨_, k', ?_, ⟨t, ⟨z, ht.symm⟩⟩, ?_⟩
    · change S (k' ≫ q.etaleBaseChange.map i)
      rw [hk']
      exact S.downward_closed hg _
    · exact j.isOpenEmbedding.injective ((congrArg (fun k ↦ k ⟨t, ⟨z, ht.symm⟩⟩) hk).trans ht)
  obtain ⟨V₃, e₃, ι, _, W, ⟨a, ha'⟩, h2, h3, h4⟩ := exists_partition q V₂ hS ⟨v₁' default, ha⟩
  choose s hs using h4
  refine ⟨V₃, e₃ ≫ i ≫ e₁, ι, inferInstance, W, fun j ↦ F.obj.map (e₃ ≫ i).op (s j), ?_, h2, h3,
    fun j ↦ ?_⟩
  · refine ⟨a, ?_⟩
    refine (congrArg (fun b ↦ e₁.left (i.left b)) ha').trans ?_
    exact congrArg (fun k ↦ k.left (default : Spec (.of Ω))) he₁
  · have h5 := hs j
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, Functor.map_comp_apply,
      Functor.map_comp_apply] at h5
    have h6 : G.obj.map (q.etaleBaseChange.map (e₃ ≫ i ≫ e₁)).op r =
        G.obj.map (q.etaleBaseChange.map e₃).op (G.obj.map (q.etaleBaseChange.map i).op r₁) := by
      rw [Functor.map_comp, Functor.map_comp, op_comp, op_comp, Functor.map_comp_apply,
        Functor.map_comp_apply]
    have h7 : u.hom.app (op V₃) (F.obj.map (e₃ ≫ i).op (s j)) =
        G.obj.map (q.etaleBaseChange.map e₃).op (G.obj.map (q.etaleBaseChange.map i).op
          (u.hom.app (op V₁) (s j))) := by
      refine (NatTrans.naturality_apply u.hom (e₃ ≫ i).op (s j)).trans ?_
      refine (congrArg (fun k ↦ G.obj.map (Quiver.Hom.op k) (u.hom.app (op V₁) (s j)))
        (q.etaleBaseChange.map_comp e₃ i)).trans ?_
      rw [op_comp, Functor.map_comp_apply]
    rw [h6, h7, h5]

end ComplementaryLemmas
