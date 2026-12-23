/-
Kerler–Lyubashenko functors of factorizing pairs see front boundaries and signatures only.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Anomaly
import Canon.Kirby.KerlerLyubashenko.Proofs.Factorisation
import Canon.Kirby.KerlerLyubashenko.Proofs.Trade
import Canon.Lemmas.Kirby.Handlebody.TradeFactor
import Canon.Lemmas.Kirby.TradeCalculus

/-!
# Invariance of Kerler–Lyubashenko functors of factorizing pairs

In every context both sides of a trade are an element of the handle before one morphism, and a
Kerler–Lyubashenko functor of a factorizing pair does not tell the two elements apart.  So it is
invariant under trades, hence changes by powers of one scalar along equal front boundaries and
factors through cobordisms with signatures.  For multiples of a factorizing pair by inverse scalars
`a⁻¹` and `a` each trade costs the factor `a²`.

## Main results

* `Kirby.IsKerlerLyubashenko.exists_signatureAnomaly`: the anomaly of such a functor.
* `Kirby.IsKerlerLyubashenko.map_eq_of_boundary_of_signature`: it sees front boundary and
  signature only.
* `Kirby.IsKerlerLyubashenko.exists_factorisation`: its factorisations.
* `Kirby.IsKerlerLyubashenko.exists_map_eq_zpow_smul`: the values of the functor of any other pair.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Kirby

open HandlebodyCat KirbyDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {J : HandlebodyCat ⥤ C} [J.Braided]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- A Kerler–Lyubashenko functor of a factorizing pair is invariant under trades in any
context. -/
theorem IsKerlerLyubashenko.map_ofDiagram_trade (hJ : IsKerlerLyubashenko J E l L)
    (hf : E.IsFactorizingPair l L) (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)) :
    J.map (ofDiagram (T.fill (KirbyDiagram.ring n))) =
      J.map (ofDiagram (T.fill (meridianCircle n))) := by
  obtain ⟨V, h₁, h₂⟩ := exists_ofDiagram_fill_trade n T
  rw [h₁, h₂]
  simp only [J.map_comp, Functor.Monoidal.map_whiskerLeft]
  rw [← hJ.map_copairingHandle_integral hf]
  simp only [J.map_comp]

/-- If the multiples of an integral and a cointegral by `a` and `a⁻¹` are a factorizing pair, the
values of a Kerler–Lyubashenko functor on two 2-handlebodies with the same front boundary and the
same signature differ by a power of `a²`. -/
theorem IsKerlerLyubashenko.exists_map_eq_zpow_smul {k : Type w} [Field k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (hJ : IsKerlerLyubashenko J E l L)
    {a : k} (ha : a ≠ 0) (hf : E.IsFactorizingPair (a • l) (a⁻¹ • L)) {X Y : HandlebodyCat}
    {W W' : X ⟶ Y} (hb : boundaryFunctor.map W = boundaryFunctor.map W')
    (hs : signature W = signature W') : ∃ n : ℤ, J.map W = (a ^ 2) ^ n • J.map W' := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  refine functor_map_rel_of_signedBoundary J (r := fun _ _ f g => ∃ n : ℤ, f = (a ^ 2) ^ n • g)
    (fun _ _ => ⟨fun f => ⟨0, by rw [zpow_zero, one_smul]⟩,
      fun {f g} ⟨n, h⟩ => ⟨-n, by rw [h, smul_smul, ← zpow_add₀ ha2, neg_add_cancel, zpow_zero,
        one_smul]⟩,
      fun {f g h} ⟨n, h₁⟩ ⟨m, h₂⟩ => ⟨n + m, by rw [h₁, h₂, smul_smul, zpow_add₀ ha2]⟩⟩)
    (fun n g h T => ?_)
    ((signedBoundaryFunctor_map_eq_iff W W').2 ⟨(boundaryFunctor_map_eq_iff W W').1 hb, hs⟩)
  obtain ⟨V, h₁, h₂⟩ := exists_ofDiagram_fill_trade n T
  refine ⟨1, ?_⟩
  rw [h₁, h₂, zpow_one]
  simp only [J.map_comp, Functor.Monoidal.map_whiskerLeft]
  rw [hJ.map_cointegralHandle_of_smul ha hf]
  simp only [J.map_comp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end Kirby

namespace Kirby

open HandlebodyCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
  [RibbonCategory C] {J : HandlebodyCat ⥤ C} [J.Braided]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}
  (hJ : IsKerlerLyubashenko J E l L) (hf : E.IsFactorizingPair l L)
include k hJ hf

/-- A Kerler–Lyubashenko functor of a factorizing pair changes by powers of one nonzero scalar
along equal front boundaries, the exponent being the shift of the signature. -/
theorem IsKerlerLyubashenko.exists_signatureAnomaly :
    ∃ δ : k, δ ≠ 0 ∧ ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
      boundaryFunctor.map W = boundaryFunctor.map W' →
        J.map W = δ ^ (signature W - signature W') • J.map W' := by
  obtain ⟨δ, hδ, key⟩ := Kirby.exists_signatureAnomaly J (exists_eq_smul_id_unit k C).1
    (exists_eq_smul_id_unit k C).2 (hJ.map_ofDiagram_trade hf) exists_trade_framedUnknots
  exact ⟨δ, hδ, fun W W' h => key W W' ((boundaryFunctor_map_eq_iff W W').1 h)⟩

/-- A Kerler–Lyubashenko functor of a factorizing pair takes equal values on 2-handlebodies with
the same front boundary and the same signature. -/
theorem IsKerlerLyubashenko.map_eq_of_boundary_of_signature {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    (hb : boundaryFunctor.map W = boundaryFunctor.map W') (hs : signature W = signature W') :
    J.map W = J.map W' := by
  obtain ⟨δ, -, key⟩ := hJ.exists_signatureAnomaly k hf
  exact map_eq_of_signatureAnomaly key hb hs

/-- A Kerler–Lyubashenko functor of a factorizing pair factors through cobordisms with signatures
and, up to powers of its scalar, through cobordisms. -/
theorem IsKerlerLyubashenko.exists_factorisation :
    ∃ (J₃ : SignedCobordismCat ⥤ C) (_ : J₃.Braided)
      (h : signedBoundaryFunctor ⋙ J₃ = J),
      NatTrans.IsMonoidal (eqToHom h) ∧
      (∀ G : SignedCobordismCat ⥤ C, signedBoundaryFunctor ⋙ G = J → G = J₃) ∧
      ∃ δ : k, δ ≠ 0 ∧
        (∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
          boundaryFunctor.map W = boundaryFunctor.map W' →
            HandlebodyCat.signature W' = HandlebodyCat.signature W + 1 →
              J₃.map (signedBoundaryFunctor.map W') =
                δ • J₃.map (signedBoundaryFunctor.map W)) ∧
        ∃ F : CobordismCat ⥤ CategoryTheory.Quotient (scalarPowerRel (C := C) δ),
          boundaryFunctor.toFunctor ⋙ F =
            J ⋙ CategoryTheory.Quotient.functor (scalarPowerRel (C := C) δ) := by
  obtain ⟨δ, hδ, key⟩ := hJ.exists_signatureAnomaly k hf
  exact exists_factorisation_of_signatureAnomaly key hδ

end Kirby
