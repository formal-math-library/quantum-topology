import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.InfinitesimalAut

/-!
# Infinitesimal automorphisms of a trivial thickening of a torsor

The product of a torsor `E` with the spectrum of the dual numbers is a trivial thickening. Over a
quasi-compact quasi-separated base the automorphisms of a trivial thickening that are the identity
on `E` are the maps `p ↦ p (1 + ε s(p))` for the global sections `s` of the adjoint bundle.

## Main results

* `AlgebraicGeometry.SchemeTorsor.infinitesimalTranslation_add`
* `ClassicalLanglands.isTrivialThickening_pullback`
* `ClassicalLanglands.IsTrivialThickening.existsUnique_section`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open HopfAlgebra
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

open ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- The total space of a torsor over a quasi-compact quasi-separated base and its product with the
group are quasi-compact and quasi-separated. -/
theorem compactSpace_tot [CompactSpace X.left] [QuasiSeparatedSpace X.left] :
    (CompactSpace E.tot.left ∧ QuasiSeparatedSpace E.tot.left) ∧
      CompactSpace (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).left ∧
        QuasiSeparatedSpace
          (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).left := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have : IsAffineHom G.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have := E.isAffineHom_proj
  have : CompactSpace E.tot.left := QuasiCompact.compactSpace_of_compactSpace E.proj.left
  have : QuasiSeparatedSpace E.tot.left := quasiSeparatedSpace_of_quasiSeparated E.proj.left
  have : IsAffineHom (fst E.tot G).left := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback E.tot.hom G.hom).flip ‹IsAffineHom G.hom›
  exact ⟨⟨‹_›, ‹_›⟩, QuasiCompact.compactSpace_of_compactSpace (fst E.tot G).left,
    quasiSeparatedSpace_of_quasiSeparated (fst E.tot G).left⟩

variable [Algebra.FiniteType k H]

/-- The point `1 + ε (s + s')` of the group is the product of `1 + ε s` and `1 + ε s'`. -/
theorem infinitesimalTranslation_add {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (ε : globalFunctions T) (hε : ε * ε = 0) (s s' : Γ(E.adjointBundle, ⊤)) :
    infinitesimalTranslation g ε hε (s + s') =
      infinitesimalTranslation g ε hε s * infinitesimalTranslation g ε hε s' := by
  have key : ∀ t, infinitesimalTranslation g ε hε t =
      globalPointsEquiv T (WithConv.toConv (infinitesimalPointHom g ε hε t)) := fun t => rfl
  rw [key, key, key, ← map_mul]
  refine congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
  rw [AlgHom.convMul_apply]
  let δ (t : Γ(E.adjointBundle, ⊤)) : H →ₗ[k] globalFunctions T :=
    evalTensor k H _ (TensorProduct.comm k _ _
      (TensorProduct.map (functionsMap g).toLinearMap LinearMap.id (E.sectionFunction t)))
  have hφ : ∀ t x, infinitesimalPointHom g ε hε t x =
      algebraMap k _ (Coalgebra.counit x) + ε * δ t x := fun _ _ => rfl
  have hδ : δ (s + s') = δ s + δ s' := by
    have e : E.sectionFunction (s + s') = E.sectionFunction s + E.sectionFunction s' := rfl
    simp only [δ, e, map_add]
  let L₁ : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor H
  let L₂ : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).rTensor H
  have h : ∀ w : H ⊗[k] H, Algebra.TensorProduct.lift (infinitesimalPointHom g ε hε s)
      (infinitesimalPointHom g ε hε s') (fun _ _ ↦ Commute.all _ _) w =
        algebraMap k _ (Coalgebra.counit (L₂ w)) + ε * (δ s (L₁ w) + δ s' (L₂ w)) := by
    intro w
    induction w with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]; abel
    | tmul a b =>
      have hL₁ : L₁ (a ⊗ₜ b) = Coalgebra.counit (R := k) b • a := by simp [L₁]
      have hL₂ : L₂ (a ⊗ₜ b) = Coalgebra.counit (R := k) a • b := by simp [L₂]
      rw [Algebra.TensorProduct.lift_tmul, hφ, hφ, hL₁, hL₂]
      simp only [map_smul]
      simp only [smul_eq_mul, map_mul, Algebra.smul_def]
      linear_combination (δ s a * δ s' b) * hε
  refine Eq.trans ?_ (h _).symm
  rw [show L₁ (Coalgebra.comul x) = x by simp [L₁], show L₂ (Coalgebra.comul x) = x by simp [L₂],
    WithConv.ofConv_toConv, hφ, hδ, LinearMap.add_apply]

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}
  {T : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

omit [Algebra.FiniteType k H] in
/-- The product of a torsor with the spectrum of the dual numbers is a trivial thickening. -/
theorem isTrivialThickening_pullback
    {i : E.tot ⟶ (E.pullback (fst X (squareZeroBase k k))).tot}
    (hi : i ≫ E.pullbackFst (fst X (squareZeroBase k k)) = 𝟙 E.tot) {p : E.tot ⟶ pointBase k}
    (hp : i ≫ (E.pullback (fst X (squareZeroBase k k))).proj ≫ snd X (squareZeroBase k k) =
      p ≫ squareZeroPoint k k) :
    IsTrivialThickening E (E.pullbackFst (fst X (squareZeroBase k k)))
      ((E.pullback (fst X (squareZeroBase k k))).proj ≫ snd X (squareZeroBase k k)) i where
  act_retraction := E.act_pullbackFst _
  act_parameter := by simp only [reassoc_of% (E.pullback (fst X (squareZeroBase k k))).act_proj]
  isIso_lift := by
    simpa using
      isIso_lift_of_isPullback (E.isPullback_pullbackFst (fst X (squareZeroBase k k))) (𝟙 _)
  incl_retraction := hi
  epsilon_incl := by rw [globalMap_epsilonFunction, hp, epsilonFunction_comp_squareZeroPoint]

variable {ρ : T.tot ⟶ E.tot} {τ : T.tot ⟶ squareZeroBase k k} {i : E.tot ⟶ T.tot}

/-- The map `p ↦ p (1 + ε s(p))` as a translation by a point `1 + ε z`. -/
theorem translate_infinitesimalTranslation (s : Γ(E.adjointBundle, ⊤)) :
    T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
      (epsilonFunction_mul_self τ) s) = T.translate (liePoint ρ τ (E.sectionFunction s)) := by
  rw [infinitesimalTranslation_eq_liePoint]

namespace IsTrivialThickening

variable (h : IsTrivialThickening E ρ τ i)
include h

/-- The map `p ↦ p (1 + ε s(p))` is the identity on the closed fibre. -/
theorem comp_translate (s : Γ(E.adjointBundle, ⊤)) :
    i ≫ T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
      (epsilonFunction_mul_self τ) s) = i := by
  rw [translate_infinitesimalTranslation]
  exact (T.comp_translate_eq_iff _ _).2 (h.comp_liePoint _)

variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- The maps `p ↦ p (1 + ε s(p))` compose as the sections add. -/
theorem translate_add (s s' : Γ(E.adjointBundle, ⊤)) :
    T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
      (epsilonFunction_mul_self τ) (s + s')) =
    T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
      (epsilonFunction_mul_self τ) s) ≫
    T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
      (epsilonFunction_mul_self τ) s') := by
  obtain ⟨⟨_, _⟩, _⟩ := SchemeTorsor.compactSpace_tot (E := E)
  have key : ∀ z z', T.translate (liePoint (H := H) ρ τ (z + z')) =
      T.translate (liePoint ρ τ z) ≫ T.translate (liePoint ρ τ z') := fun z z' => by
    rw [SchemeTorsor.translate_comp_translate,
      h.comp_liePoint_eq ((T.comp_translate_eq_iff _ _).2 (h.comp_liePoint z))
        (h.translate_parameter _) z', ← liePoint_add]
  rw [translate_infinitesimalTranslation, translate_infinitesimalTranslation,
    translate_infinitesimalTranslation]
  exact key _ _

/-- The map `p ↦ p (1 + ε s(p))` commutes with the action. -/
theorem act_translate (s : Γ(E.adjointBundle, ⊤)) :
    T.act ≫ T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
        (epsilonFunction_mul_self τ) s) =
      lift (fst _ _ ≫ T.translate (SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ)
        (epsilonFunction_mul_self τ) s)) (snd _ _) ≫ T.act := by
  obtain ⟨⟨_, _⟩, _, _⟩ := SchemeTorsor.compactSpace_tot (E := E)
  rw [translate_infinitesimalTranslation]
  exact (T.act_translate_iff _).2 ((h.covariant_liePoint_iff _).2 s.2)

/-- **Infinitesimal automorphisms are sections of the adjoint bundle**: a map of the thickening
that is the identity on the closed fibre is `p ↦ p (1 + ε s(p))` for exactly one section `s`. -/
theorem existsUnique_section (φ : T ⟶ T) (hφ : i ≫ φ.hom = i) :
    ∃! s : Γ(E.adjointBundle, ⊤), T.translate (SchemeTorsor.infinitesimalTranslation ρ
      (epsilonFunction τ) (epsilonFunction_mul_self τ) s) = φ.hom := by
  obtain ⟨⟨_, _⟩, _, _⟩ := SchemeTorsor.compactSpace_tot (E := E)
  obtain ⟨g, hg, huniq⟩ := T.existsUnique_translate _ φ.hom_proj
  obtain ⟨z, rfl, hz⟩ := h.existsUnique_liePoint g ((T.comp_translate_eq_iff _ _).1 (by rwa [hg]))
  have hz' := (h.covariant_liePoint_iff z).1
    ((T.act_translate_iff _).1 (by rw [hg]; exact φ.act_hom))
  refine ⟨⟨z, hz'⟩, (translate_infinitesimalTranslation _).trans hg, fun s hs =>
    Subtype.ext (hz _ ?_)⟩
  exact huniq _ ((translate_infinitesimalTranslation s).symm.trans hs)

end IsTrivialThickening

end ClassicalLanglands
