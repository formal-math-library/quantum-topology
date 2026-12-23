import Canon.AlgebraicGeometry.Spectral.FpqcSheaf
import Canon.Lemmas.ComplementaryLemmas.Torsor.Product

/-!
# Points of fpqc sheaves

The points of an fpqc sheaf glue along faithfully flat maps, and it turns finite products of
algebras into products.

## Main results

* `ComplementaryLemmas.Torsor.gluesPoints_of_isFpqcSheaf`
* `ComplementaryLemmas.Torsor.preservesFiniteProducts_of_isFpqcSheaf`
-/

universe u

open CategoryTheory Limits Opposite

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}

/-- The points of an fpqc sheaf glue along faithfully flat maps. -/
theorem gluesPoints_of_isFpqcSheaf (hF : CommAlgCat.IsFpqcSheaf F) : GluesPoints F := by
  intro R S φ hφ e he
  obtain ⟨hflat, hsurj⟩ := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hφ
  have hP : Presieve.singleton φ.op ∈ (CommAlgCat.fpqcPrecoverage k).coverings (op R) := by
    refine ⟨?_, 1, fun _ ↦ op S, fun _ ↦ φ.op, fun _ ↦ Presieve.singleton_self _, fun p ↦ ?_⟩
    · rintro _ _ ⟨⟩
      exact hflat
    · obtain ⟨q, hq⟩ := hsurj p
      exact ⟨0, q, hq⟩
  have h := ((isSheaf_iff_isSheaf_of_type _ _).1 hF).isSheafFor_of_mem_precoverage hP
  rw [Presieve.isSheafFor_singleton] at h
  exact h e fun a b hab ↦ he a.unop b.unop (Quiver.Hom.op_inj hab)

/-- An fpqc sheaf has exactly one point over the zero algebra. -/
theorem nonempty_unique_obj_of_isFpqcSheaf (hF : CommAlgCat.IsFpqcSheaf F) (R : CommAlgCat.{u} k)
    [Subsingleton R] : Nonempty (Unique (F.obj R)) := by
  have hP : (⊥ : Presieve (op R)) ∈ (CommAlgCat.fpqcPrecoverage k).coverings (op R) :=
    ⟨fun _ _ h ↦ h.elim, 0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun p : PrimeSpectrum R ↦ isEmptyElim p⟩
  have h := ((isSheaf_iff_isSheaf_of_type _ _).1 hF).isSheafFor_of_mem_precoverage hP
  obtain ⟨e, -, he⟩ := h (fun _ _ hf ↦ hf.elim) fun _ _ _ _ _ _ _ hf ↦ hf.elim
  exact ⟨⟨⟨e⟩, fun e' ↦ he e' fun _ _ hf ↦ hf.elim⟩⟩

/-- An fpqc sheaf turns products of two algebras into products. -/
theorem bijective_map_fst_snd_of_isFpqcSheaf (hF : CommAlgCat.IsFpqcSheaf F)
    (R₁ R₂ : CommAlgCat.{u} k) :
    Function.Bijective fun p : F.obj (CommAlgCat.of k (R₁ × R₂)) ↦
      (F.map (CommAlgCat.ofHom (AlgHom.fst k R₁ R₂)) p,
        F.map (CommAlgCat.ofHom (AlgHom.snd k R₁ R₂)) p) := by
  let Y : Fin 2 → (CommAlgCat.{u} k)ᵒᵖ := ![op R₁, op R₂]
  let f : ∀ i, Y i ⟶ op (CommAlgCat.of k (R₁ × R₂)) := fun i ↦ match i with
    | 0 => (CommAlgCat.ofHom (AlgHom.fst k R₁ R₂)).op
    | 1 => (CommAlgCat.ofHom (AlgHom.snd k R₁ R₂)).op
  have hP : Presieve.ofArrows Y f ∈
      (CommAlgCat.fpqcPrecoverage k).coverings (op (CommAlgCat.of k (R₁ × R₂))) := by
    refine ⟨?_, 2, Y, f, Presieve.ofArrows.mk, fun p ↦ ?_⟩
    · rintro _ _ ⟨i⟩
      fin_cases i
      · exact @IsLocalization.flat _ R₁ _ _ (RingHom.fst R₁ R₂).toAlgebra _ IsLocalization.away_fst
      · exact @IsLocalization.flat _ R₂ _ _ (RingHom.snd R₁ R₂).toAlgebra _ IsLocalization.away_snd
    · have hp : ((1, 0) : R₁ × R₂) ∈ p.asIdeal ∨ ((0, 1) : R₁ × R₂) ∈ p.asIdeal :=
        p.isPrime.mem_or_mem (by
          rw [Prod.mk_mul_mk, mul_zero, zero_mul]
          exact p.asIdeal.zero_mem)
      rcases hp with hp | hp
      · have h : p ∈ Set.range (PrimeSpectrum.comap (RingHom.snd R₁ R₂)) := by
          rw [range_comap_of_surjective _ _ Prod.snd_surjective]
          rintro ⟨a, b⟩ (rfl : b = 0)
          simpa using p.asIdeal.mul_mem_left (a, 0) hp
        exact ⟨1, h⟩
      · have h : p ∈ Set.range (PrimeSpectrum.comap (RingHom.fst R₁ R₂)) := by
          rw [range_comap_of_surjective _ _ Prod.fst_surjective]
          rintro ⟨a, b⟩ (rfl : a = 0)
          simpa using p.asIdeal.mul_mem_left (0, b) hp
        exact ⟨0, h⟩
  have h := ((isSheaf_iff_isSheaf_of_type _ _).1 hF).isSheafFor_of_mem_precoverage hP
  rw [Presieve.isSheafFor_arrows_iff] at h
  have hzero : ∀ {Z : CommAlgCat.{u} k} (a : R₁ ⟶ Z) (b : R₂ ⟶ Z),
      CommAlgCat.ofHom (AlgHom.fst k R₁ R₂) ≫ a = CommAlgCat.ofHom (AlgHom.snd k R₁ R₂) ≫ b →
        ∀ e e' : F.obj Z, e = e' := fun {Z} a b hab e e' ↦ by
    have h1 : a.hom 1 = b.hom 0 :=
      congrArg (fun g : CommAlgCat.of k (R₁ × R₂) ⟶ Z ↦ g.hom (1, 0)) hab
    rw [map_one, map_zero] at h1
    have : Subsingleton Z := subsingleton_of_zero_eq_one h1.symm
    obtain ⟨hu⟩ := nonempty_unique_obj_of_isFpqcSheaf hF Z
    exact Subsingleton.elim e e'
  have hc : ∀ (e₁ : F.obj R₁) (e₂ : F.obj R₂), ∃! e : F.obj (CommAlgCat.of k (R₁ × R₂)),
      F.map (CommAlgCat.ofHom (AlgHom.fst k R₁ R₂)) e = e₁ ∧
        F.map (CommAlgCat.ofHom (AlgHom.snd k R₁ R₂)) e = e₂ := fun e₁ e₂ ↦ by
    let x : ∀ i, F.obj (Y i).unop := fun i ↦ match i with
      | 0 => e₁
      | 1 => e₂
    have hx : Presieve.Arrows.Compatible (unopUnop _ ⋙ F) f x := by
      intro i j Z a b hab
      replace hab : (f i).unop ≫ a.unop = (f j).unop ≫ b.unop := Quiver.Hom.op_inj hab
      fin_cases i <;> fin_cases j
      · rw [show a = b from Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun r ↦
          congrArg (fun g : CommAlgCat.of k (R₁ × R₂) ⟶ Z.unop ↦ g.hom (r, 0)) hab))]
      · exact hzero a.unop b.unop hab _ _
      · exact hzero b.unop a.unop hab.symm _ _
      · rw [show a = b from Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun r ↦
          congrArg (fun g : CommAlgCat.of k (R₁ × R₂) ⟶ Z.unop ↦ g.hom (0, r)) hab))]
    obtain ⟨e, he, hu⟩ := h x hx
    exact ⟨e, ⟨he 0, he 1⟩, fun e' he' ↦ hu e' fun i ↦ by fin_cases i; exacts [he'.1, he'.2]⟩
  exact ⟨fun e e' he ↦ (hc _ _).unique ⟨rfl, rfl⟩ (Prod.ext_iff.1 he.symm),
    fun ⟨e₁, e₂⟩ ↦ (hc e₁ e₂).exists.imp fun _ ↦ Prod.ext_iff.2⟩

/-- An fpqc sheaf turns finite products of algebras into products. -/
theorem preservesFiniteProducts_of_isFpqcSheaf (hF : CommAlgCat.IsFpqcSheaf F) :
    PreservesFiniteProducts F := by
  have : PreservesLimit (Functor.empty.{0} (CommAlgCat.{u} k)) F := by
    obtain ⟨hu⟩ := nonempty_unique_obj_of_isFpqcSheaf hF (CommAlgCat.of k PUnit)
    have hl : IsTerminal (CommAlgCat.of k PUnit.{u + 1}) := isTerminalOfSubsingleton _
    exact preservesLimit_of_preserves_limit_cone hl
      ((isLimitMapConeEmptyConeEquiv F _).symm ((Types.isTerminalEquivUnique _).symm hu))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal F
  have : PreservesLimitsOfShape (Discrete WalkingPair) F := ⟨fun {K} ↦ by
    let R₁ := K.obj ⟨.left⟩
    let R₂ := K.obj ⟨.right⟩
    obtain ⟨hl⟩ := nonempty_isLimit_binaryFan (T := CommAlgCat.of k (R₁ × R₂))
      (u₁ := CommAlgCat.ofHom (AlgHom.fst k R₁ R₂)) (u₂ := CommAlgCat.ofHom (AlgHom.snd k R₁ R₂))
      Function.bijective_id
    have : PreservesLimit (pair R₁ R₂) F := preservesLimit_of_preserves_limit_cone hl
      ((isLimitMapConeBinaryFanEquiv F _ _).symm ?_)
    · exact preservesLimit_of_iso_diagram F (diagramIsoPair K).symm
    · let E := Equiv.ofBijective _ (bijective_map_fst_snd_of_isFpqcSheaf hF R₁ R₂)
      refine BinaryFan.isLimitMk (fun s ↦ TypeCat.ofHom fun x ↦ E.symm (s.fst x, s.snd x))
        (fun s ↦ ?_) (fun s ↦ ?_) fun s m hm hm' ↦ ?_
      · ext x
        exact (Prod.ext_iff.1 (E.apply_symm_apply (s.fst x, s.snd x))).1
      · ext x
        exact (Prod.ext_iff.1 (E.apply_symm_apply (s.fst x, s.snd x))).2
      · ext x
        refine (E.symm_apply_eq.2 ?_).symm
        exact Prod.ext (ConcreteCategory.congr_hom hm.symm x)
          (ConcreteCategory.congr_hom hm'.symm x)⟩
  exact .of_preserves_binary_and_terminal F

end ComplementaryLemmas.Torsor
