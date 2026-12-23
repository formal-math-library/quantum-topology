import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualTori
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SplittingTransport
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.SemiInfiniteRelative

/-!
# Conjugates of dual maximal tori

For dual tori `T` and `T*` and elements `g` of `G` and `g'` of `G*` the tori `g T g⁻¹` and `g' T* g'⁻¹`
are again in duality, if they are stable under the Frobenius endomorphisms and these act on the characters
of the two tori by adjoint maps.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

section Conjugation

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

theorem convPostcomp_ofId (g : WithConv (H →ₐ[k] k)) : convPostcomp (Algebra.ofId k k) g = g :=
  WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)

theorem convPostcomp_comp {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (g : WithConv (H →ₐ[k] k)) :
    convPostcomp f (convPostcomp (Algebra.ofId k A) g) = convPostcomp (Algebra.ofId k B) g :=
  WithConv.ofConv_injective (AlgHom.ext fun _ => f.commutes _)

/-- The comorphism `adjoint g` is that of the conjugation with `g`. -/
theorem pointsComap_adjoint (g x : Points k H k) :
    pointsComap (adjoint g.val) k x = g * x * g⁻¹ := by
  refine Units.ext ?_
  change convPostcomp x.val.ofConv (adjointConv g.val) = _
  rw [adjointConv, map_mul, map_mul, convPostcomp_comp, convPostcomp_comp, convPostcomp_ofId,
    convPostcomp_ofId, Units.val_mul, Units.val_mul, ← Units.val_inv_eq_inv_val]
  rfl

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y]

/-- The splitting of `G` conjugated by `g`. -/
def conjSplitting (G : SplitReductiveGroup k H ι X Y) (g : Points k H k) :
    SplitReductiveGroup k H ι X Y :=
  comapSplitting G (ψ := adjoint g.val) (ψ' := adjoint (g.val)⁻¹)
    (congrArg Units.val (inv_mul_cancel (conjugation g.val)))
    (congrArg Units.val (mul_inv_cancel (conjugation g.val)))

theorem torusPoint_conjSplitting (G : SplitReductiveGroup k H ι X Y) (g : Points k H k)
    (t : Multiplicative X →* k) :
    torusPoint ((conjSplitting G g).torus : H →ₐ[k] AddMonoidAlgebra k X) t =
      g * torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t * g⁻¹ := by
  have e : ((conjSplitting G g).torus : H →ₐ[k] AddMonoidAlgebra k X) =
      (G.torus : H →ₐ[k] AddMonoidAlgebra k X).comp (adjoint g.val : H →ₐ[k] H) := rfl
  rw [e, torusPoint_comp, pointsComap_adjoint]

omit [Module.Finite ℤ X] in
/-- The value of a function on the torus at the image of a point. -/
theorem lift_mapDomain (t : Multiplicative X →* k) (f : X →+ X) (b : AddMonoidAlgebra k X) :
    AddMonoidAlgebra.lift k k X (t.comp f.toMultiplicative) b =
      AddMonoidAlgebra.lift k k X t (AddMonoidAlgebra.mapDomain f b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, AddMonoidAlgebra.mapDomain_add]
  | single x r => simp

end Conjugation

namespace DualTori

variable {k : Type u} [Field k] [Infinite k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {φ : H →ₐc[k] H} {φ' : H' →ₐc[k] H'} {ι X Y : Type u} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (P : DualTori φ φ' ι X Y)

include P in
/-- A function on the torus is determined by its values at the points. -/
theorem eq_of_forall_lift {a b : AddMonoidAlgebra k X}
    (h : ∀ t, AddMonoidAlgebra.lift k k X t a = AddMonoidAlgebra.lift k k X t b) : a = b := by
  let ev (x : X) : (Multiplicative X →* k) →* k := ⟨⟨fun t => t (.ofAdd x), rfl⟩, fun _ _ => rfl⟩
  have hev : Function.Injective ev := by
    intro x y hxy
    by_contra hne
    obtain ⟨t, ht⟩ := P.exists_apply_ne_one (sub_ne_zero.2 hne)
    refine ht ?_
    have h1 : t (.ofAdd x) = t (.ofAdd y) := DFunLike.congr_fun hxy t
    rw [sub_eq_add_neg, ofAdd_add, map_mul, h1, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
      map_one]
  have hli := (linearIndependent_monoidHom (Multiplicative X →* k) k).comp ev hev
  have key : a.coeff = b.coeff := by
    refine hli (funext fun t => ?_)
    have h1 := h t
    rw [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.lift_apply] at h1
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Finset.sum_apply, Finset.sum_apply]
    exact h1
  exact AddMonoidAlgebra.ext key

variable {g : Points k H k} {g' : Points k H' k} {f : X →+ X} {f' : Y →+ Y}
  (hf : ∀ t, pointsEnd φ k (g * P.point t * g⁻¹) = g * P.point (t.comp f.toMultiplicative) * g⁻¹)
  (hf' : ∀ t, pointsEnd φ' k (g' * P.point' t * g'⁻¹) =
    g' * P.point' (t.comp f'.toMultiplicative) * g'⁻¹)
  (adj : ∀ x y, P.splitting.rootDatum.toLinearMap (f x) y =
    P.splitting.rootDatum.toLinearMap x (f' y))

/-- The conjugates of dual tori by `g` and `g'`, if the Frobenius endomorphisms act on the characters by
the adjoint maps `f` and `f'`. -/
def conj : DualTori φ φ' ι X Y where
  splitting := conjSplitting P.splitting g
  splitting' := conjSplitting P.splitting' g'
  rootDatum_eq := P.rootDatum_eq
  frobenius := f
  frobenius' := f'
  torus_apply h := P.eq_of_forall_lift fun t => by
    have h1 := congrArg (fun x : Points k H k => x.val.ofConv h) (hf t)
    simp only [point, ← torusPoint_conjSplitting] at h1
    exact h1.trans (lift_mapDomain t f _)
  torus_apply' h := P.symm.eq_of_forall_lift fun t => by
    have h1 := congrArg (fun x : Points k H' k => x.val.ofConv h) (hf' t)
    simp only [point', ← torusPoint_conjSplitting] at h1
    exact h1.trans (lift_mapDomain t f' _)
  adjoint := adj

theorem point_conj (t : Multiplicative X →* k) :
    (P.conj hf hf' adj).point t = g * P.point t * g⁻¹ :=
  torusPoint_conjSplitting _ _ _

theorem point'_conj (t : Multiplicative Y →* k) :
    (P.conj hf hf' adj).point' t = g' * P.point' t * g'⁻¹ :=
  torusPoint_conjSplitting _ _ _

theorem isConj_conj : P.IsConj (P.conj hf hf' adj) ⊤ ⊤ :=
  ⟨rfl, ⟨g, trivial, P.point_conj hf hf' adj⟩, ⟨g', trivial, P.point'_conj hf hf' adj⟩⟩

end DualTori

end ComplementaryLemmas

end
