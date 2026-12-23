import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.Postnikov.ZeroHomology
import Mathlib.RingTheory.Smooth.Basic

/-!
# Étale coverings over a map with a nilpotent retraction on `H₀` come from extensions

Let `u : S ⟶ P` be a map from a semifree algebra to a connective one with a retraction `π` on `H₀`
whose kernel is nilpotent, for instance one bijective on `H₀`.  An étale covering of the animated
algebra of `P` gives an extension `E` of `S` that is flat and is étale and faithfully flat on `H₀`,
namely a model of the base change along `π`, and it maps under `P` to the animated algebra of every
`Q` whose `H₀` is the pushout along `u` of that of the first copower of `E`: étale algebras lift
along nilpotent thickenings and étale edges are coCartesian for `π₀`.

* `DerivedGeometry.exists_cellExtension_dominating`: the result.
* `DerivedGeometry.exists_retraction_of_bijective`: the case of a map bijective on `H₀`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open animatedAlgebras

/-- An étale covering base changed along a map of rings, with the map to it. -/
theorem exists_etale_baseChange {P S B : Type u} [CommRing P] [CommRing S] [CommRing B]
    (π : P →+* S) (φ : P →+* B) (hφ : φ.Etale) (hφ' : φ.FaithfullyFlat) :
    ∃ (B' : Type u) (_ : CommRing B') (ψ : S →+* B') (σ : B →+* B'),
      ψ.Etale ∧ ψ.FaithfullyFlat ∧ σ.comp φ = ψ.comp π := by
  let f := CommRingCat.ofHom π
  let g := CommRingCat.ofHom φ
  exact ⟨_, inferInstance, (pushout.inl f g).hom, (pushout.inr f g).hom,
    RingHom.Etale.isStableUnderBaseChange.pushout_inl RingHom.Etale.respectsIso f g hφ,
    RingHom.FaithfullyFlat.isStableUnderBaseChange.pushout_inl RingHom.FaithfullyFlat.respectsIso
      f g hφ', congrArg CommRingCat.Hom.hom (pushout.condition (f := f) (g := g)).symm⟩

/-- Maps out of an étale algebra lift to a pushout along a map with a nilpotent retraction. -/
theorem exists_lift_of_isPushout {S P T Q : CommRingCat.{u}} {u : S ⟶ P} {b : S ⟶ T} {f : P ⟶ Q}
    {u' : T ⟶ Q} (h : IsPushout u b f u') (π : P →+* S) (hπ : π.comp u.hom = RingHom.id S)
    (hker : IsNilpotent (RingHom.ker π)) {B : Type u} [CommRing B] (φ : P →+* B) (hφ : φ.Etale)
    (σ : B →+* T) (hσ : σ.comp φ = b.hom.comp π) :
    ∃ θ : B →+* Q, θ.comp φ = f.hom := by
  obtain ⟨ρ, hρf, hρu⟩ : ∃ ρ : Q ⟶ T, f ≫ ρ = CommRingCat.ofHom π ≫ b ∧ u' ≫ ρ = 𝟙 T :=
    ⟨h.desc (CommRingCat.ofHom π ≫ b) (𝟙 T) (by
      rw [← Category.assoc, Category.comp_id]
      exact (congrArg (· ≫ b) (CommRingCat.hom_ext hπ)).trans (Category.id_comp b)),
      h.inl_desc _ _ _, h.inr_desc _ _ _⟩
  let I : Ideal Q := (RingHom.ker π).map f.hom
  have hI : RingHom.ker ρ.hom ≤ I := by
    let q : Q ⟶ CommRingCat.of (Q ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
    have e : ρ ≫ u' ≫ q = q := by
      refine h.hom_ext ?_ ?_
      · rw [reassoc_of% hρf, ← reassoc_of% h.w]
        refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
        refine Ideal.Quotient.eq.2 ?_
        show f.hom (u.hom (π x)) - f.hom x ∈ I
        rw [← map_sub]
        exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2
          (by rw [map_sub, ← RingHom.comp_apply, hπ, RingHom.id_apply, sub_self]))
      · rw [reassoc_of% hρu]
    intro x hx
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    have := (ConcreteCategory.congr_hom e x).symm
    rw [ConcreteCategory.comp_apply, show ρ x = 0 from hx, map_zero] at this
    exact this
  have hn : IsNilpotent (RingHom.ker ρ.hom) := by
    obtain ⟨n, hn⟩ := hker
    refine ⟨n, le_bot_iff.1 ((Ideal.pow_right_mono hI n).trans ?_)⟩
    rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]
  algebraize [φ, f.hom, b.hom.comp π]
  let g : Q →ₐ[P] T :=
    { ρ.hom with commutes' := fun x => ConcreteCategory.congr_hom hρf x }
  let s : B →ₐ[P] T := { σ with commutes' := fun x => RingHom.congr_fun hσ x }
  have hsurj : Function.Surjective g := fun t => ⟨u'.hom t, ConcreteCategory.congr_hom hρu t⟩
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective s g hsurj hn).toRingHom,
    RingHom.ext fun x => AlgHom.commutes _ x⟩

variable {k : Type u} [CommRing k]

/-- A map bijective on `H₀` has a retraction on `H₀` with nilpotent kernel. -/
theorem exists_retraction_of_bijective {S P : CommDGAlgCat.{u} k} {u₀ : S ⟶ P}
    (h : Function.Bijective (homologyZeroMap u₀)) :
    ∃ π : P.homologyZero →+* S.homologyZero,
      π.comp (homologyZeroMap u₀) = RingHom.id _ ∧ IsNilpotent (RingHom.ker π) :=
  ⟨(RingEquiv.ofBijective _ h).symm.toRingHom,
    RingHom.ext fun x => (RingEquiv.ofBijective _ h).symm_apply_apply x, 1, by
      rw [pow_one, Ideal.zero_eq_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).1 (RingEquiv.ofBijective _ h).symm.injective⟩

variable [Algebra ℚ k]

/-- A map on `H₀` compatible with that of a map of semifree algebras, as a map of algebras. -/
theorem exists_hom_algebraEdge {R E : {R : CommDGAlgCat.{u} k // IsSemifree R}} (F : R.1 ⟶ E.1)
    {B₀ : CommAlgCat.{u} k}
    (ψ : nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) ⟶ B₀)
    (θ : B₀ →+* E.1.homologyZero)
    (h : ∀ c, θ (ψ.hom (vertexPiZeroEquiv R c)) = homologyZeroMap F c) :
    ∃ i, ψ ≫ i = arrowBelow (piZero k) ((algebraEdge F).map (toAnimated k)) := by
  let χ := arrowBelow (piZero k) ((algebraEdge F).map (toAnimated k))
  let θ' := (vertexPiZeroEquiv E).toRingHom.comp θ
  have hθ : ∀ x, θ' (ψ.hom x) = χ.hom x := fun x => by
    obtain ⟨c, rfl⟩ := (vertexPiZeroEquiv R).surjective x
    exact (congrArg (vertexPiZeroEquiv E) (h c)).trans (homEquiv_algebraEdge_toAnimated F c).symm
  exact ⟨CommAlgCat.ofHom
    { θ' with
      commutes' := fun r =>
        ((congrArg θ' (ψ.hom.commutes r).symm).trans (hθ _)).trans (χ.hom.commutes r) },
    CommAlgCat.hom_ext (AlgHom.ext hθ)⟩

/-- **Coverings come from extensions.** -/
theorem exists_cellExtension_dominating (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S P : CommDGAlgCat.{u} k} (hS : IsSemifree S) (hP : ∀ i < 0, P.obj.deg i = ⊥) (u₀ : S ⟶ P)
    (hu₀ : ∃ π : P.homologyZero →+* S.homologyZero,
      π.comp (homologyZeroMap u₀) = RingHom.id _ ∧ IsNilpotent (RingHom.ker π))
    {B : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (e : Edge ((toAnimated k).app _ (algebraVertex (resolvedAlgebra P))) B)
    (he : animatedAlgebras.IsEtale e.edge) (he' : animatedAlgebras.IsFaithfullyFlat e.edge) :
    ∃ E : CellExtension S,
      IsFlatMap E.incl ∧ (homologyZeroMap E.incl).Etale ∧
        (homologyZeroMap E.incl).FaithfullyFlat ∧
        ∀ {Q : CommDGAlgCat.{u} k} (u₁ : E.copower 1 ⟶ Q) (f : P ⟶ Q),
          (∀ i < 0, Q.obj.deg i = ⊥) →
          IsPushout (zeroRingMap u₀) (zeroRingMap (E.copowerBase 1)) (zeroRingMap f)
            (zeroRingMap u₁) →
          ∃ r : Edge B ((toAnimated k).app _ (algebraVertex (resolvedAlgebra Q))),
            Nonempty (Edge.CompStruct e r ((algebraEdge (R := resolvedAlgebra P)
              (S := resolvedAlgebra Q) (resolutionMap f)).map (toAnimated k))) := by
  obtain ⟨π, hπ, hker⟩ := hu₀
  have hsurj := bijective_homologyZeroMap_resolutionProj hP
  let q := vertexPiZeroEquiv (resolvedAlgebra P)
  let g := nerve.homEquiv (e.map (piZero k))
  let w := (RingEquiv.ofBijective _ hsurj).symm.trans q
  let φ := g.hom.toRingHom.comp w.toRingHom
  have het : φ.Etale := RingHom.Etale.respectsIso.2 _ _
    ((animatedAlgebras.homEquiv_map_piZero_iff RingHom.Etale.respectsIso e).2 he.2)
  have hff : φ.FaithfullyFlat := RingHom.FaithfullyFlat.respectsIso.2 _ _
    ((animatedAlgebras.homEquiv_map_piZero_iff RingHom.FaithfullyFlat.respectsIso e).2 he'.2)
  obtain ⟨B', _, ψ, σ, hψ, hψ', hσ⟩ := exists_etale_baseChange π φ het hff
  obtain ⟨n, g₀, E', F', e₀, he₀, hflat, sq, -, -⟩ := exists_standard_model ψ hψ
  obtain ⟨E, p, hp, hpF⟩ := exists_copower_factorization hS (sq.isSemifree hS) F'
  have hp₀ := bijective_homologyZeroMap_of_isHomologyBijective hp
  have hbase : IsFlatMap (E.copowerBase 1) := IsFlatMap.of_comp_bijective hp (hpF.symm ▸ hflat)
  let e₁ := e₀.trans (RingEquiv.ofBijective _ hp₀).symm
  have he₁ : ∀ s, e₁ (ψ s) = homologyZeroMap (E.copowerBase 1) s := fun s =>
    (RingEquiv.ofBijective _ hp₀).injective (((RingEquiv.ofBijective _ hp₀).apply_symm_apply
      _).trans ((he₀ s).trans (by rw [← hpF, homologyZeroMap_comp]; rfl)))
  have hd := bijective_homologyZeroMap_of_isHomologyBijective
    (isHomologyBijective_of_inverse E.copowerOneDesc_copowerPoint E.copowerPoint_copowerOneDesc)
  have hincl : homologyZeroMap E.incl =
      (e₁.trans (RingEquiv.ofBijective _ hd)).toRingHom.comp ψ := by
    refine RingHom.ext fun s =>
      Eq.trans ?_ (congrArg (homologyZeroMap E.copowerOneDesc) (he₁ s)).symm
    rw [← RingHom.comp_apply, ← homologyZeroMap_comp, ← E.incl_copowerPoint 1 0, Category.assoc,
      E.copowerPoint_copowerOneDesc, Category.comp_id]
  refine ⟨E, E.isFlatMap_incl_of_copowerBase_one hbase,
    hincl ▸ RingHom.Etale.respectsIso.1 _ _ hψ,
    hincl ▸ RingHom.FaithfullyFlat.respectsIso.1 _ _ hψ', fun {Q} u₁ f hQ hpo => ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := exists_lift_of_isPushout hpo π hπ hker φ het (e₁.toRingHom.comp σ)
    (RingHom.ext fun x => (congrArg e₁ (RingHom.congr_fun hσ x)).trans (he₁ (π x)))
  have hQ₀ := bijective_homologyZeroMap_resolutionProj hQ
  have h₁ : ∀ y, θ₀ (φ (homologyZeroMap (resolutionProj P) y)) =
      homologyZeroMap (resolutionProj Q) (homologyZeroMap (resolutionMap f) y) := fun y =>
    (RingHom.congr_fun hθ₀ _).trans (RingHom.congr_fun ((homologyZeroMap_comp _ _).symm.trans
      ((congrArg homologyZeroMap (resolutionMap_proj f).symm).trans (homologyZeroMap_comp _ _))) y)
  have h₂ : ∀ y, w (homologyZeroMap (resolutionProj P) y) = q y := fun y =>
    congrArg q ((RingEquiv.ofBijective _ hsurj).symm_apply_apply y)
  obtain ⟨θ, hθ⟩ := exists_hom_algebraEdge (R := resolvedAlgebra P) (E := resolvedAlgebra Q)
    (resolutionMap f) g ((RingEquiv.ofBijective _ hQ₀).symm.toRingHom.comp θ₀) fun y => by
      refine (RingEquiv.symm_apply_eq (RingEquiv.ofBijective _ hQ₀)).2 ?_
      show θ₀ (g.hom (q y)) = _
      rw [← h₂ y]
      exact h₁ y
  have hco : IsCoCartesianEdge (piZero k) e.edge := isCoCartesianEdge_of_isEtale hT he
  obtain ⟨r, -, hr⟩ := hco.exists_comp_eq (p := piZero k) (e := e)
    ((algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra Q)
      (resolutionMap f)).map (toAnimated k)) θ hθ
  exact ⟨r, hr⟩

end DerivedGeometry

end
