/-
Diagrams of embeddings over a B-manifold as diagrams of models.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarConstancy
import Canon.Bridge.Proofs.FactorizationHomology.Conical.ModelDescent
import Canon.Bridge.Proofs.FactorizationHomology.Conical.ModelsOver
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringColimit
import Canon.Lemmas.Topology.Conical.MemberEdge
import Canon.Lemmas.Topology.Conical.OneMemberDiagram
import Canon.Bridge.Proofs.InfinityCat.RightFibrationCover

/-!
# Diagrams of embeddings over a `B`-manifold

The objects of the `∞`-category of `B`-manifolds are one-member families, so their members give a
map to singular manifolds.  A diagram of objects over `M` that consists of embeddings is read
there as an ordinary diagram of models over the member of `M`, the images of the models being
those of the objects, and its cocone as the cone of that diagram.

## Main results

* `Topology.SnglrFam.exists_member_markAt_ofNerve`
* `BManifold.exists_models_of_isByEmbeddings`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  SimplicialCategory InfinityCat Set
open Topology.SnglrFam (SendsPoint IsOverPt markAt)

noncomputable section

namespace Topology.SnglrFam

/-- The member of a chain of one-member families is a chain of singular manifolds. -/
theorem exists_member_markAt_ofNerve {d : SimplexCategoryᵒᵖ} (S : (nerve SnglrFam).obj d)
    (hσ : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app d S)) :
    ∃ γ : (nerve SnglrInfty).obj d,
      (CoherentNerve.ofNerve SnglrInfty).app d γ =
        snglrMarkedNerve.member.app d (markAt hσ 0) := by
  obtain ⟨⟨n⟩⟩ := d
  change ComposableArrows SnglrFam n at S
  have hc : ∀ a, (S.obj a).card = 1 := fun a => hσ.card ⟨a⟩
  have hi : ∀ {a b} (f : a ⟶ b) (i : Fin (S.obj a).card),
      ∃ j, HomSimplex.index (S.map f) i = some j := fun {a b} f i => by
    have e := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down n ⋙ S) (ULift.up a) (ULift.up b) (ULift.up_le.2 (leOfHom f))
    have hv := ((homEquiv' _ _).symm_apply_eq.1
      ((CoherentNerve.underlying_map _ _).symm.trans e)).trans (homEquiv'_eq _)
    have h := hσ.index ⟨a⟩ ⟨b⟩ (op ⦋0⦌)
      (homEquiv' _ _ (CoherentNerve.edgePath (ULift.up a) (ULift.up b)
        (ULift.up_le.2 (leOfHom f)))) i
    exact ⟨_, (congrArg (fun g => HomSimplex.index g i) hv).symm.trans h⟩
  exact ⟨_, (member_markAt_ofNerve_comp S hc hi (𝟭 _) hσ).symm⟩

/-- The images of the embeddings of an edge between one-member families are those of the
embedding of its member. -/
theorem exists_mem_range_edge_iff {b : snglrTensorNerve _⦋1⦌} (hσ : IsOverPt 1 b) {N : SnglrFam}
    (h : b.obj ⟨⟨1⟩⟩ = N) {j : Fin N.card} (hj : ∀ l, l = j) {A : SnglrInfty} (u : A ⟶ N.mem j)
    (hu : snglrMarkedNerve.member.app (op ⦋1⦌) (markAt hσ 0) =
      (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ u))
    (x : (N.mem j).space.carrier) :
    let g : HomSimplex _ N (op ⦋0⦌) := (CoherentNerve.underlying b).map
      (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫ eqToHom h
    (∃ (i : _) (h' : g.index i = some j), x ∈ range fun z => (g.map i j h').1 (0, z)) ↔
      x ∈ range fun z => u.1 (0, z) := by
  subst h
  intro g
  let g₀ : b.obj ⟨⟨0⟩⟩ ⟶ b.obj ⟨⟨1⟩⟩ := (CoherentNerve.underlying b).map
    (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))
  have hb : b = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g₀) :=
    CoherentNerve.eq_ofOrderFunctor_mk₁ b
  have hg : g = g₀ := Category.comp_id g₀
  rw [hg]
  have hσ₀ : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g₀)) := hb ▸ hσ
  let i₀ : Fin (b.obj ⟨⟨0⟩⟩).card := Fin.cast (hσ.card ⟨0⟩).symm (0 : Fin 1)
  have hi : ∀ l, l = i₀ := fun l => Fin.ext (by
    have hc : (b.obj ⟨⟨0⟩⟩).card = 1 := hσ.card ⟨0⟩
    have := l.isLt
    have := i₀.isLt
    omega)
  have hi₀ : HomSimplex.index g₀ i₀ = some j := by
    have h' := hσ₀.index ⟨0⟩ ⟨1⟩ (op ⦋0⦌)
      (CoherentNerve.Chains.edge (ULift.up (0 : Fin 2)) (ULift.up 1)
        (ULift.up_le.2 (Fin.zero_le _)) (op ⦋0⦌)) i₀
    exact h'.trans (congrArg some (hj _))
  have hm := CoherentNerve.ofNerve_app_injective SnglrInfty (op ⦋1⦌)
    ((member_markAt_ofNerve g₀ hσ₀ hi hj hi₀).symm.trans
      ((congrArg (snglrMarkedNerve.member.app (op ⦋1⦌)) (markAt_congr hb hσ hσ₀ 0)).symm.trans hu))
  obtain ⟨e, e', he⟩ := (Arrow.mk_eq_mk_iff _ _).1 (congrArg ComposableArrows.arrowEquiv hm)
  have hrange : (range fun z => (HomSimplex.map g₀ i₀ j hi₀).1 (0, z)) =
      range fun z => u.1 (0, z) := by
    change (b.obj ⟨⟨0⟩⟩).mem i₀ = A at e
    subst e
    rw [show (HomSimplex.map g₀ i₀ j hi₀ : (b.obj ⟨⟨0⟩⟩).mem i₀ ⟶ _) = u from
      he.trans ((Category.id_comp _).trans (Category.comp_id u))]
  refine ⟨fun ⟨i, h', hx⟩ => ?_, fun hx => ⟨i₀, hi₀, hrange ▸ hx⟩⟩
  obtain rfl := hi i
  exact hrange ▸ hx

end Topology.SnglrFam

namespace Topology.Model

/-- The chains of models as simplices of the nerve of singular manifolds. -/
def chainsMap (M : SnglrInfty) : nerve (Model M) ⟶ snglrNerve where
  app m := ↾fun c => (CoherentNerve.ofNerve SnglrInfty).app m (c ⋙ diagram M)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun c =>
    NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrInfty) θ (c ⋙ diagram M)

end Topology.Model

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The members of a map to one-member families that consists of embeddings are chains of
singular manifolds and open embeddings. -/
theorem exists_chains_of_isByEmbeddings {K : SSet.{1}}
    (c : K ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}))
    (hc : IsByEmbeddings B (c ≫ (underlying (mfldTensor.proj B P)).ι)) :
    ∃ γ : K ⟶ nerve SnglrInfty,
      γ ≫ CoherentNerve.ofNerve SnglrInfty = c ≫ underlyingMember B P := by
  obtain ⟨s, hs⟩ := hc
  have hb : ∀ m z, (c.app m z).1.base = (CoherentNerve.ofNerve SnglrFam).app m (s.app m z) :=
    fun m z => ((ConcreteCategory.congr_hom (congr_app hs m) z).symm :)
  have hγ : ∀ m z, ∃ γ : (nerve SnglrInfty).obj m,
      (CoherentNerve.ofNerve SnglrInfty).app m γ =
        (c ≫ underlyingMember B P).app m z := fun m z => by
    have h := isOverPt_base (forgetOn B P) (c.app m z).2
    have h' : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app m (s.app m z)) := hb m z ▸ h
    obtain ⟨γ, hγ⟩ := SnglrFam.exists_member_markAt_ofNerve _ h'
    exact ⟨γ, hγ.trans ((congrArg (snglrMarkedNerve.member.app m)
      (SnglrFam.markAt_congr (hb m z) h h' 0).symm).trans
        (rfl :))⟩
  choose γ hγ using hγ
  refine ⟨{ app := fun m => ↾γ m, naturality := fun m m' θ => ?_ },
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ (hγ m)⟩
  refine ConcreteCategory.hom_ext _ _ fun z => CoherentNerve.ofNerve_app_injective SnglrInfty m' ?_
  exact ((hγ m' (K.map θ z)).trans (NatTrans.naturality_apply (c ≫ underlyingMember B P) θ z)).trans
    ((congrArg (snglrNerve.map θ) (hγ m z).symm).trans
      (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrInfty) θ (γ m z)).symm)

/-- The chains of singular manifolds with the morphisms in a larger universe. -/
private def upChains : nerve SnglrInfty ⟶ nerve (ULiftHom.{1} SnglrInfty) where
  app _ := ↾fun x => x ⋙ ULiftHom.up

private theorem upChains_down {m : SimplexCategoryᵒᵖ} (x : (nerve SnglrInfty).obj m) :
    upChains.app m x ⋙ ULiftHom.down = x :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable {T : Type 1} [Category.{1} T]

/-- A cylinder of chains of singular manifolds ending at a manifold is the cone of a diagram of
models over it. -/
theorem exists_models_of_cylinder {M₀ : SnglrInfty}
    (Γ : nerve T ⊗ Δ[1] ⟶ nerve (ULiftHom.{1} SnglrInfty))
    (h₁ : ι₁ ≫ Γ = SSet.const (nerveEquiv.symm (ULiftHom.objUp.{1} M₀))) :
    ∃ W : T ⥤ Model M₀, ∀ m z, (Γ.app m z) ⋙ ULiftHom.down =
      (SSet.coneChain W (Model.self M₀) (fun t => Model.le_self (W.obj t))).app m z ⋙
        Model.diagram M₀ := by
  obtain ⟨⟨pt, leg⟩, hc, hpt⟩ := exists_nerveCocone_eq (F := functorOfNerveMap (ι₀ ≫ Γ)) Γ _
    (nerveMap_functorOfNerveMap _).symm h₁
  have hpt' : ULiftHom.objUp.{1} M₀ = pt := (nerveEquiv.symm.injective hpt).symm
  revert leg
  generalize functorOfNerveMap (ι₀ ≫ Γ) = G
  subst hpt'
  intro leg hc _
  have hnat : ∀ {t t' : T} (a : t ⟶ t'),
      (G.map a).down ≫ (leg.app t').down = (leg.app t).down := fun a =>
    congrArg ULift.down ((leg.naturality a).trans (Category.comp_id _))
  let W : T ⥤ Model M₀ :=
    { obj := fun t => ⟨ULiftHom.objDown (G.obj t), (leg.app t).down⟩
      map := fun {t t'} a => homOfLE (by
        rintro _ ⟨x, rfl⟩
        exact ⟨(G.map a).down.1 (0, x), congrArg (fun h => h.1 (0, x)) (hnat a)⟩) }
  refine ⟨W, fun m ⟨U, e⟩ => ?_⟩
  refine (congrArg (fun x : (nerve (ULiftHom.{1} SnglrInfty)).obj m => x ⋙ ULiftHom.down)
    (ConcreteCategory.congr_hom (congr_app hc m) ((U, e) : (nerve T ⊗ Δ[1]).obj m)).symm).trans ?_
  let τ := fun i => (SSet.stdSimplex.objEquiv e).toOrderHom i
  let A : T → Fin 2 → Model M₀ := fun t j => if j = 0 then W.obj t else Model.self M₀
  let P := transformationFunctor leg ⋙ ULiftHom.down
  have hobj : ∀ t j, P.obj (j, t) = (Model.diagram M₀).obj (A t j) := fun t j => by
    fin_cases j <;> rfl
  have hmap : ∀ {t t' : T} (g : t ⟶ t') {j j'} (hj : j ⟶ j') (h : A t j ⟶ A t' j'),
      P.map ((hj, g) : (j, t) ⟶ (j', t')) ≍ (Model.diagram M₀).map h := by
    intro t t' g j j' hj h
    fin_cases j <;> fin_cases j'
    · exact heq_of_eq ((congrArg ULift.down (Category.id_comp (G.map g))).trans
        (Model.eq_lift (leOfHom h) (hnat g)))
    · exact heq_of_eq ((congrArg ULift.down (Category.comp_id (leg.app t))).trans
        (Model.diagram_map_self h).symm)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom hj) (by decide)
    · exact heq_of_eq ((congrArg ULift.down
        (Category.id_comp (𝟙 (ULiftHom.objUp.{1} M₀)))).trans (Model.diagram_map_self h).symm)
  exact CategoryTheory.Functor.hext (fun i => hobj (U.obj i) (τ i)) fun i i' φ =>
    hmap (U.map φ) (homOfLE ((SSet.stdSimplex.objEquiv e).toOrderHom.monotone (leOfHom φ)))
      (homOfLE (SSet.ite_le_ite ((SSet.stdSimplex.objEquiv e).toOrderHom.monotone (leOfHom φ))
        (W.map (U.map φ)).le (Model.le_self _)))

/-- A diagram of objects over `M` by embeddings is a diagram of models over the manifold of `M`,
with the same images, and its cocone is the cone of the models. -/
theorem exists_models_of_isByEmbeddings {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
    (d : nerve T ⟶ altSliceOver (SSet.yonedaEquiv.symm M))
    (hd : IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι)) :
    ∃ W : T ⥤ Model (memberObj M),
      (∀ (t : T) x, memberPoint M x ∈ overRange M (d.app _ (nerveEquiv.symm t)) ↔
        x ∈ (W.obj t).image) ∧
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ underlyingMember B P =
        SSet.coneChain W (Model.self (memberObj M)) (fun t => Model.le_self (W.obj t)) ≫
          Model.chainsMap (memberObj M) := by
  let M₀ := memberObj M
  let c := (d ▷ Δ[1]) ≫ altSliceOver.cocone M
  obtain ⟨γ, hγ⟩ := exists_chains_of_isByEmbeddings c hd
  let D := ULiftHom.{1} SnglrInfty
  let Γ : nerve T ⊗ Δ[1] ⟶ nerve D := γ ≫ upChains
  have h₁ : ι₁ ≫ Γ = SSet.const (nerveEquiv.symm (ULiftHom.up.obj M₀ : D)) := by
    let v₀ : (nerve SnglrInfty) _⦋0⦌ := nerveEquiv.symm M₀
    have hγ₁ : ι₁ ≫ γ = SSet.const v₀ := by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t =>
        CoherentNerve.ofNerve_app_injective SnglrInfty m ?_
      have h : ι₁ ≫ c = SSet.const M := by
        rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, SSet.comp_const]
      have e : ι₁ ≫ γ ≫ CoherentNerve.ofNerve SnglrInfty =
          SSet.const ((underlyingMember B P).app _ M) := by
        refine (congrArg (fun φ => ι₁ ≫ φ) hγ).trans ?_
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ underlyingMember B P) h)).trans
          (SSet.const_comp _ _)
      refine (ConcreteCategory.congr_hom (congr_app e m) t).trans ?_
      rw [underlyingMember_eq_objectVertex]
      exact (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrInfty) _ v₀).symm
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ upChains) hγ₁)).trans ?_
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact ComposableArrows.ext₀ rfl
  obtain ⟨W, hW⟩ := exists_models_of_cylinder (M₀ := M₀) Γ h₁
  have hcone : ∀ m z, (CoherentNerve.ofNerve SnglrInfty).app m
      ((SSet.coneChain W (Model.self M₀) (fun t => Model.le_self (W.obj t))).app m z ⋙
        Model.diagram M₀) = (c ≫ underlyingMember B P).app m z := fun m z => by
    have e : (γ ≫ CoherentNerve.ofNerve SnglrInfty).app m z = (c ≫ underlyingMember B P).app m z :=
      ConcreteCategory.congr_hom (congr_app hγ m) z
    rw [← e, NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine congrArg _ ?_
    exact (hW m z).symm.trans (upChains_down (γ.app m z))
  refine ⟨W, fun t x => ?_, SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z =>
    (hcone m z).symm⟩
  let t₀ : (nerve T) _⦋0⦌ := nerveEquiv.symm t
  let z₁ : (nerve T ⊗ Δ[1] : SSet.{1}) _⦋1⦌ :=
    ((nerve T).σ 0 t₀, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
  have he : c.app (op ⦋1⦌) z₁ = overEdge M (d.app _ t₀) := Subtype.ext
    ((component_eq_app_σ ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι) t₀).symm.trans (app_cocone_eq_overEdge t₀))
  have hchain : (SSet.coneChain W (Model.self M₀) (fun t => Model.le_self (W.obj t))).app
      (op ⦋1⦌) z₁ ⋙ Model.diagram M₀ = ComposableArrows.mk₁ (W.obj t).hom := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (Model.diagram_map_self (a := W.obj t) (homOfLE (Model.le_self _))).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine SnglrFam.exists_mem_range_edge_iff (isOverPt_base (forgetOn B P) (overEdge M _).2)
    (familyOf_target M _) (fun l => Fin.ext (by
      have h : (familyOf M.1).card = 1 := card_familyOf
      omega)) (W.obj t).hom ?_ x
  exact (congrArg ((underlyingMember B P).app (op ⦋1⦌)) he).symm.trans
    ((hcone (op ⦋1⦌) z₁).symm.trans
      (congrArg ((CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌)) hchain))

end BManifold

end
