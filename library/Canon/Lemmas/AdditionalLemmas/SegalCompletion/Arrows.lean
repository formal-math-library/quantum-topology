import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.UnderVertex.InitialTrivial

/-!
# The space of arrows between two vertices, by simplices of one dimension more

The simplices of a simplicial set `S` with first vertex `x`, whose face opposite to it is constant
with value `z`, form a simplicial set: the space of arrows from `x` to `z`, in one dimension less.
A trivial fibration `p : S ⟶ T` induces a trivial fibration of these spaces.

## Main definitions

* `AdditionalLemmas.SegalCompletion.arrows x z`, `AdditionalLemmas.SegalCompletion.arrowsMap p`.

## Main results

* `AdditionalLemmas.SegalCompletion.rlp_arrowsMap`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.underVertex

namespace AdditionalLemmas.SegalCompletion

variable {S T : SSet.{u}}

/-- The simplices with first vertex `x` whose opposite face is constant with value `z`. -/
def arrows (x z : S _⦋0⦌) : (underVertex x).Subcomplex where
  obj n := {σ | (forget x).app n σ = S.map (SimplexCategory.const n.unop ⦋0⦌ 0).op z}
  map {m n} g σ hσ := by
    change (forget x).app n _ = _
    rw [NatTrans.naturality_apply, show (forget x).app m σ = _ from hσ, ← Functor.map_comp_apply]
    rfl

variable {x z : S _⦋0⦌} {x' z' : T _⦋0⦌}

/-- The map of spaces of arrows that a map of simplicial sets induces. -/
def arrowsMap (p : S ⟶ T) (hx : p.app _ x = x') (hz : p.app _ z = z') :
    (arrows x z : SSet.{u}) ⟶ (arrows x' z' : SSet.{u}) where
  app n := ↾fun σ => ⟨⟨p.app _ σ.1.1, by
    rw [← NatTrans.naturality_apply, σ.1.2, hx]⟩, by
    subst hz
    exact (NatTrans.naturality_apply p _ _).symm.trans ((congrArg (p.app n) σ.2).trans
      (NatTrans.naturality_apply p _ _))⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (Subtype.ext (NatTrans.naturality_apply p _ _))

/-- The first vertex of a simplex is strongly initial. -/
theorem isStronglyInitial_zero (n : ℕ) :
    IsStronglyInitial (stdSimplex.obj₀Equiv.symm 0 : (Δ[n] : SSet.{u}) _⦋0⦌) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} n
  refine isStronglyInitial_of_leftAnodyne ?_
  rw [yonedaEquiv_symm_zero]
  exact leftAnodyne_vertexZero n

/-- A trivial fibration induces trivial fibrations of the spaces of arrows. -/
theorem rlp_arrowsMap {p : S ⟶ T} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (hx : p.app _ x = x') (hz : p.app _ z = z') :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (arrowsMap p hx hz) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {top bot} sq => ?_⟩
  let β := SSet.yonedaEquiv bot
  let b : (Δ[m + 1] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm β.1.1
  -- the simplices of `S` over those of the simplex `b`
  let P : (S ⊗ Δ[m + 1] : SSet.{u}).Subcomplex :=
    { obj := fun n => {w | p.app n w.1 = b.app n w.2}
      map := fun {n k} f w hw => by
        change p.app k (S.map f w.1) = b.app k ((Δ[m + 1] : SSet.{u}).map f w.2)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, show p.app n w.1 = _ from hw] }
  let a : (P : SSet.{u}) _⦋0⦌ := ⟨(x, stdSimplex.obj₀Equiv.symm 0), hx.trans β.1.2.symm⟩
  have ha : IsStronglyInitial a := fun n σ hσ => by
    obtain ⟨t, ht⟩ := isStronglyInitial_zero (m + 1) n (σ ≫ P.ι ≫ snd _ _)
      (congrArg (fun w : (P : SSet.{u}) _⦋0⦌ => w.1.2) hσ)
    have := hp ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
    have sq' : CommSq (σ ≫ P.ι ≫ fst _ _) ∂Δ[n + 1].ι p (t ≫ b) := ⟨by
      rw [← Category.assoc ∂Δ[n + 1].ι, ht]
      ext k s
      exact (σ.app k s).2⟩
    refine ⟨Subcomplex.lift (lift sq'.lift t) ?_, ?_⟩
    · rintro k _ ⟨s, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right k) s
    · exact SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left k) s)
        (ConcreteCategory.congr_hom (NatTrans.congr_app ht k) s))
  have := rlp_monomorphisms_forget ha ∂Δ[m].ι (MorphismProperty.monomorphisms.infer_property _)
  have hbot : ∀ (n) (θ : (Δ[m] : SSet.{u}).obj n),
      (bot.app n θ).1.1 = T.map (cons (stdSimplex.objEquiv θ)).op β.1.1 := fun n θ => by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply bot]
    rfl
  have htop : ∀ (n) (θ : (∂Δ[m] : SSet.{u}).obj n), p.app _ (top.app n θ).1.1 =
      T.map (cons (stdSimplex.objEquiv θ.1)).op β.1.1 := fun n θ => by
    have h := congrArg (fun w => w.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) θ)
    exact h.trans (hbot n θ.1)
  let top' : (∂Δ[m] : SSet.{u}) ⟶ underVertex a :=
    { app := fun n => ↾fun θ => ⟨⟨((top.app n θ).1.1,
        stdSimplex.objEquiv.symm (cons (stdSimplex.objEquiv θ.1))), htop n θ⟩,
        Subtype.ext (Prod.ext (top.app n θ).1.2 rfl)⟩
      naturality := fun n k f => ConcreteCategory.hom_ext _ _ fun θ => by
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
        · exact congrArg (fun w => w.1.1) (NatTrans.naturality_apply top f θ)
        · exact congrArg stdSimplex.objEquiv.symm (hom_ext_cons rfl fun _ => rfl) }
  let bot' : (Δ[m] : SSet.{u}) ⟶ (P : SSet.{u}) :=
    Subcomplex.lift (lift (SSet.const z) (SSet.stdSimplex.map (tailFace ⦋m⦌))) (by
      rintro n _ ⟨θ, rfl⟩
      change p.app n (S.map _ z) = T.map (stdSimplex.objEquiv θ ≫ tailFace ⦋m⦌).op β.1.1
      rw [op_comp, Functor.map_comp_apply, NatTrans.naturality_apply, hz]
      refine Eq.trans ?_ (congrArg (T.map (stdSimplex.objEquiv θ).op) β.2).symm
      rw [← Functor.map_comp_apply]
      rfl)
  have sq' : CommSq top' ∂Δ[m].ι (forget a) bot' := ⟨by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun θ =>
      Subtype.ext (Prod.ext ?_ ?_)
    · exact (top.app n θ).2
    · exact congrArg stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _ rfl)⟩
  let s := SSet.yonedaEquiv sq'.lift
  have hf : (forget a).app _ s = SSet.yonedaEquiv bot' := by
    rw [← SSet.yonedaEquiv_comp, sq'.fac_right]
  have hs : s.1.1.2 = stdSimplex.objEquiv.symm (𝟙 _) := stdSimplex.objEquiv.injective <| by
    refine hom_ext_cons ?_ fun i => ?_
    · exact congrArg (fun w => (stdSimplex.objEquiv w.1.2).toOrderHom 0) s.2
    · exact congrArg (fun w => (stdSimplex.objEquiv w.1.2).toOrderHom i) hf
  have hs' : p.app _ s.1.1.1 = β.1.1 := by
    refine s.1.2.trans ?_
    rw [hs]
    exact T.map_id_apply _ _
  refine ⟨⟨⟨SSet.yonedaEquiv.symm ⟨⟨s.1.1.1, ?_⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact congrArg (fun w => w.1.1) s.2
  · refine (congrArg (fun w => w.1.1) hf).trans ?_
    rfl
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun θ =>
      Subtype.ext (Subtype.ext ?_)
    refine Eq.trans ?_ (congrArg (fun w => w.1.1.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left n) θ))
    conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply sq'.lift]
    rfl
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    exact (congrArg ((arrowsMap p hx hz).app _) (Equiv.apply_symm_apply _ _)).trans
      (Subtype.ext (Subtype.ext hs'))

end AdditionalLemmas.SegalCompletion
