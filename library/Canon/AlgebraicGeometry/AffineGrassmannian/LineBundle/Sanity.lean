import Canon.AlgebraicGeometry.AffineGrassmannian.LineBundle

section

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineGrassmannian.Sanity

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {Z : Type u} [CommGroup Z]

/-- The Picard functor of `ζ` sends the automorphism `z ∈ Z` of a torsor to the action of `z` on its
line bundle that the `Z`-structure of `ζ` prescribes, that is, to multiplication by `ζ(z)` and not by
its inverse. -/
theorem picardFunctor_map_eq_zStructure (ζ : Z →* (AffineGrassmannian k H R → Rˣ))
    (E : Core (ObjectProperty.FullSubcategory fun E : Action (Type u) Z => E.IsTorsor))
    (φ : E ⟶ E) (z : Z) (hφ : ∀ e, φ.iso.hom.hom.hom e = E.of.obj.ρ z e) :
    (picardFunctor k H ζ).map φ = (zStructure k H ζ z).app ((picardFunctor k H ζ).obj E) := by
  refine funext fun x => ModuleCat.hom_ext <| LinearMap.ext fun s => Subtype.ext <| funext fun e => ?_
  have h₁ : φ.iso.hom.hom.hom (φ.iso.inv.hom.hom e) = e :=
    congrArg (fun f => f.hom.hom e) φ.iso.inv_hom_id
  have h₂ := s.2 z (φ.iso.inv.hom.hom e)
  rw [← hφ, h₁] at h₂
  change s.1 (φ.iso.inv.hom.hom e) = (ζ z x : R) * s.1 e
  rw [h₂, Units.mul_inv_cancel_left]

/-- The quotient `t/e ∈ Z` of two points of a torsor is equivariant in `t`. -/
theorem exists_quotient {E : Action (Type u) Z} (hE : E.IsTorsor) (e : E.V) :
    ∃ d : E.V → Z, (∀ t, E.ρ (d t) e = t) ∧ (∀ z t, d (E.ρ z t) = z * d t) ∧ d e = 1 := by
  choose d hd hd' using fun t => hE.2 e t
  refine ⟨d, hd, fun z t => (hd' _ _ ?_).symm,
    (hd' _ _ (congrArg (fun f : E.V ⟶ E.V => f e) (map_one E.ρ))).symm⟩
  exact (congrArg (fun f : E.V ⟶ E.V => f e) (map_mul E.ρ z (d t))).trans (congrArg _ (hd t))

/-- If `q = [e, s(e)]` for every `e` is a point of the contracted product `E ×^Z R^*` (the push-forward
of the torsor `E` along `ζ(·)(x)`), its coordinate function `s` lies in the fibre of `E ×^Z O_GR`. -/
theorem coordinate_mem_twistFibre (ζ : Z →* (AffineGrassmannian k H R → Rˣ)) (E : Action (Type u) Z)
    (hE : E.IsTorsor) (x : AffineGrassmannian k H R)
    (q : MulAction.Pushforward (fun (z : Z) (e : E.V) => E.ρ z e) fun z _ => ζ z x) (s : E.V → Rˣ)
    (hs : ∀ e, q = Quot.mk _ (e, s e)) : (fun e => (s e : R)) ∈ twistFibre k H ζ E x := by
  intro z e
  obtain ⟨d, -, hd, -⟩ := exists_quotient hE e
  let F : MulAction.Pushforward (fun (z : Z) (e : E.V) => E.ρ z e) (fun z _ => ζ z x) → Rˣ :=
    Quot.lift (fun p => ζ (d p.1) x * p.2) (by
      rintro ⟨t, m⟩ ⟨t', m'⟩ ⟨g, h₁, h₂⟩
      dsimp only at h₁ h₂ ⊢
      subst h₁
      rw [h₂, hd, map_mul, Pi.mul_apply, ← mul_assoc, mul_comm (ζ g x)])
  have h : ζ (d (E.ρ z e)) x * s (E.ρ z e) = ζ (d e) x * s e :=
    congrArg F ((hs (E.ρ z e)).symm.trans (hs e))
  rw [hd, map_mul, Pi.mul_apply, mul_assoc, mul_left_comm] at h
  have h' : s (E.ρ z e) = (ζ z x)⁻¹ * s e := eq_inv_mul_of_mul_eq (mul_left_cancel h)
  exact congrArg Units.val h'

/-- The fibre of the line bundle of a torsor `E` is a line: evaluation at a point `e ∈ E` is an
isomorphism onto `R`. For `E = Z` and `e = 1` it identifies the image of the trivial torsor with
`O_GR`. -/
theorem twistFibre_eval_bijective (ζ : Z →* (AffineGrassmannian k H R → Rˣ)) (E : Action (Type u) Z)
    (hE : E.IsTorsor) (x : AffineGrassmannian k H R) (e : E.V) :
    Function.Bijective fun s : twistFibre k H ζ E x => s.1 e := by
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_quotient hE e
  refine ⟨fun s t h => Subtype.ext <| funext fun a => ?_,
    fun r => ⟨⟨fun a => ((ζ (d a) x)⁻¹ : Rˣ) * r, fun z a => ?_⟩, ?_⟩⟩
  · dsimp only at h
    rw [← hd a, s.2, t.2, h]
  · change ((ζ (d (E.ρ z a)) x)⁻¹ : Rˣ) * r = ((ζ z x)⁻¹ : Rˣ) * (((ζ (d a) x)⁻¹ : Rˣ) * r)
    rw [hd₁, map_mul, Pi.mul_apply, mul_inv, Units.val_mul, mul_assoc]
  · change ((ζ (d e) x)⁻¹ : Rˣ) * r = r
    rw [hd₂, map_one, Pi.one_apply, inv_one, Units.val_one, one_mul]

end AlgebraicGeometry.AffineGrassmannian.Sanity

end
