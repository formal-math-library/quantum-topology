import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.InfinityCat.EquivalentFunctors


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {O C D E Q M : SSet.{u}}

def inertArrowCategory (pO : O ⟶ finPointedNerve.{u}) : ((ihom Δ[1]).obj O).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsInertOver pO (edgeOfArrowVertex v)

/-- `F : ∏ C_{X i} ⟶ C_y` is a tensor product functor of the operation `φ` from the objects `X i` to
`y`, where `p : C ⟶ O` is an `O`-monoidal ∞-category.

The vertex `x` over `⟨n⟩` stands for the family `X`, by inert edges `ρ i : x ⟶ X i` over the maps
`ρⁱ`, and `φ` is an active edge from `x` to `y`.  The functor `s` turns a family of objects of the
fibres `C_{X i}` into an object of `C_x`: followed by the functor `C_x ⟶ C_{X i}` of `ρ i` it is
equivalent to the `i`-th projection.  Then `F` is equivalent to `s` followed by the functor
`C_x ⟶ C_y` of `φ`.

Both conditions ask for natural equivalence, not for equality, so that a functor equivalent to a
tensor product functor is one as well. -/
def IsMultimorphismTensorFunctor (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) {n : ℕ}
    (x : O _⦋0⦌) {y : O _⦋0⦌} (X : Fin n → O _⦋0⦌) (ρ : Fin n → O _⦋1⦌) (φ : O _⦋1⦌)
    (F : (∏ᶜ fun i => fiber p (X i)) ⟶ fiber p y) : Prop :=
  pO.app _ x = finStarVertex n ∧
  (∀ i, IsInertOver pO (ρ i) ∧ O.δ 1 (ρ i) = x ∧ O.δ 0 (ρ i) = X i ∧
    pO.app _ (ρ i) = finStarEdge (FinPointed.proj n i)) ∧ O.δ 1 φ = x ∧ O.δ 0 φ = y ∧
  ∃ (s : (∏ᶜ fun i => fiber p (X i)) ⟶ fiber p x) (G : fiber p x ⟶ fiber p y),
    (∀ i, ∃ T : fiber p x ⟶ fiber p (X i),
      IsFibreTransport p (ρ i) T ∧
        InfinityCat.AreEquivalentFunctors (s ≫ T) (Pi.π (fun i => fiber p (X i)) i)) ∧
    IsOperadTensorFunctor pO p φ G ∧ InfinityCat.AreEquivalentFunctors F (s ≫ G)

structure IsNorm (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (qE : E ⟶ C) (r : Q ⟶ O)
    (α : pullback r p ⟶ E) : Prop where
  monoidal : IsOMonoidal pO p
  isofibration : IsIsofibration qE ∧ IsIsofibration r
  operad : IsInfinityOperad (qE ≫ p ≫ pO) ∧ IsInfinityOperad (r ≫ pO)
  inert : (∀ e, IsInertOver (qE ≫ p ≫ pO) e → IsInertOver (p ≫ pO) (qE.app _ e)) ∧
    ∀ e, IsInertOver (r ≫ pO) e → IsInertOver pO (r.app _ e)
  over : α ≫ qE = pullback.snd r p
  universal : ∀ (O'' : SSet.{u}) (pO'' : O'' ⟶ finPointedNerve.{u}) (g : O'' ⟶ O),
    IsInfinityOperad pO'' → IsOperadMap pO'' pO g →
    let A := edgePreservingFunctors g r (IsInertOver pO'') (IsInertOver (r ≫ pO))
    let B := edgePreservingFunctors (pullback.snd g p) qE
      (IsInertOver (pullback.snd g p ≫ p ≫ pO)) (IsInertOver (qE ≫ p ≫ pO))
    ∃ θ : (A : SSet.{u}) ⟶ B,
      (∃ Ψ : pullback g p ⊗ (A : SSet.{u}) ⟶ pullback r p,
        Ψ ≫ pullback.fst r p = (pullback.fst g p ▷ _) ≫
          (O'' ◁ (A.ι ≫ pullback.fst ((ihom O'').map r) _)) ≫ (ihom.ev O'').app Q ∧
        Ψ ≫ pullback.snd r p = fst _ _ ≫ pullback.snd g p ∧
        uncurry (θ ≫ B.ι ≫ pullback.fst ((ihom (pullback g p)).map qE) _) = Ψ ≫ α) ∧
      IsCategoricalEquivalence θ

def IsFunctionOperad (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (q : D ⟶ O) (r : Q ⟶ O)
    (α : pullback r p ⟶ pullback p q) : Prop :=
  (IsIsofibration q ∧ IsInfinityOperad (q ≫ pO) ∧
    ∀ e, IsInertOver (q ≫ pO) e → IsInertOver pO (q.app _ e)) ∧
  IsNorm pO p (pullback.fst p q) r α

/-- The functor `G : C_y ⟶ D_y` is the value at the functors `F i : C_{X i} ⟶ D_{X i}` of the
operation that `φ` induces on the fibres of the function ∞-operad of `p : C ⟶ O` and `q : D ⟶ O`,
both `O`-monoidal ∞-categories: `G` is a left Kan extension of `⊗_φ ∘ ∏ F i` along the tensor
product functor `⊗_φ` of `C`.

Here `Tc` and `Td` are tensor product functors of `φ` for `C` and for `D`
(`IsMultimorphismTensorFunctor`), determined up to equivalence.  At every object `c` of `C_y` the
value of `G` is a colimit over the comma of `Tc` and `c`, and `G` has a universal unit `η`. -/
def IsFunctionOperadFiberOperation (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (q : D ⟶ O)
    {n : ℕ} (x : O _⦋0⦌) {y : O _⦋0⦌} (X : Fin n → O _⦋0⦌) (ρ : Fin n → O _⦋1⦌) (φ : O _⦋1⦌)
    (F : ∀ i, fiber p (X i) ⟶ fiber q (X i)) (G : fiber p y ⟶ fiber q y) : Prop :=
  ∃ (Tc : (∏ᶜ fun i => fiber p (X i)) ⟶ fiber p y) (Td : (∏ᶜ fun i => fiber q (X i)) ⟶ fiber q y),
    IsMultimorphismTensorFunctor pO p x X ρ φ Tc ∧ IsMultimorphismTensorFunctor pO q x X ρ φ Td ∧
    (∀ c : (fiber p y) _⦋0⦌, ∃ κ : (coconeSpace (comma.toProd Tc (const (X := Δ[0]) c) ≫
        fst _ _ ≫ Limits.Pi.map F ≫ Td)) _⦋0⦌, IsColimitCocone κ ∧ coconeApex κ = G.app _ c) ∧
    ∃ η : Δ[1] ⊗ (∏ᶜ fun i => fiber p (X i)) ⟶ fiber q y,
      IsUniversalUnit Tc (Limits.Pi.map F ≫ Td) G η

abbrev normSpan (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) {K : SSet.{u}} (k : K ⟶ O) :
    SSet.{u} :=
  pullback (lift ((inertArrowCategory pO).ι ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0))
    ((inertArrowCategory pO).ι ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1))) (k ⊗ₘ p)

def normSpanMap (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) {K N : SSet.{u}} {k : K ⟶ O}
    {π : N ⟶ O} (h : K ⟶ N) (hk : h ≫ π = k) : normSpan pO p k ⟶ normSpan pO p π :=
  pullback.map _ _ _ _ (𝟙 _) (h ⊗ₘ 𝟙 C) (𝟙 _)
    (by simp only [Category.comp_id, comp_lift, Category.id_comp])
    (by rw [Category.comp_id, tensorHom_comp_tensorHom, Category.id_comp, hk])

structure RelativeNorm (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (qE : E ⟶ C) where
  carrier : SSet.{u}
  proj : carrier ⟶ O
  taut : normSpan pO p proj ⟶ E
  taut_over : taut ≫ qE = pullback.snd _ _ ≫ snd _ _
  universal : ∀ (K : SSet.{u}) (k : K ⟶ O) (F : normSpan pO p k ⟶ E),
    F ≫ qE = pullback.snd _ _ ≫ snd _ _ → ∃! h : K ⟶ carrier, ∃ hk : h ≫ proj = k,
      normSpanMap pO p h hk ≫ taut = F

def RelativeNorm.operad {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O} {qE : E ⟶ C}
    (N : RelativeNorm pO p qE) : N.carrier.Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e : (normSpan pO p (yonedaEquiv.symm v ≫ N.proj)) _⦋1⦌,
    IsInertOver (p ≫ pO)
      ((pullback.snd _ ((yonedaEquiv.symm v ≫ N.proj) ⊗ₘ p) ≫ snd _ C).app _ e) →
      IsInertOver (qE ≫ p ≫ pO) ((normSpanMap pO p (yonedaEquiv.symm v) rfl ≫ N.taut).app _ e)

def relativeAlgebraInfinityOperad {O O' O'' : InfinityOperad.{u}}
    (f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet) (q : C ⟶ O''.toSSet) :
    (pullback ((ihom O'.toSSet).map q) (curry ((β_ O'.toSSet O.toSSet).hom ≫ f))).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e, IsInertOver O'.proj e →
    IsInertOver (q ≫ O''.proj)
      ((homOfVertex ((pullback.fst ((ihom O'.toSSet).map q) _).app _ v)).app _ e)

def correspondenceOperadAlgebras (pM : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (m : M ⟶ O)
    (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) : (relativeFunctorSpace m q).Subcomplex :=
  edgePreservingFunctors m q (IsInertOver (pM ≫ fst _ _)) (IsInertOver (q ≫ pO))

end SSet
