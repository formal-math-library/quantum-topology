/-
Lifts of cyclic subquotients to a thickening.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismClosed
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# Lifts of cyclic subquotients to a thickening

An affine morphism that carries the data of a subquotient `S` into those of `S₀` gives a map from
the sheaf of `S` to the direct image of that of `S₀`.  Where both are cyclic on corresponding
generators, the ideal of `S₀` is the image of that of `S` and the functions killed by the morphism
are multiples of a parameter `a` modulo the ideal, this map is onto and kills the multiples of `a`.
If moreover `a` kills only its multiples modulo the ideal, it does so on the sheaf.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Subquotient.imageHom`
* `Subquotient.surjective_imageHom`, `Subquotient.exists_map_eq_of_imageHom_eq_zero`
* `Subquotient.IsCyclicBy.smulExact_tot`
-/

open CategoryTheory CategoryTheory.Linear Matrix DirectSum LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q} (ρ : Comorphism W A) {ι : Type} (S : W.Subquotient ι)
  (S₀ : A.Subquotient ι) (hexp : ∀ i, S₀.exp i = S.exp i)
  (hnum : ∀ U, ∀ v ∈ S.num U, ρ.app U ∘ v ∈ S₀.num (ρ.base U))
  (hden : ∀ U, ∀ v ∈ S.den U, ρ.app U ∘ v ∈ S₀.den (ρ.base U))

include hexp hnum in
theorem comp_mem_weightPart {B : W.Site} {v : ι → W.ring B.pos} (hv : v ∈ S.weightPart B) :
    ρ.app B.pos ∘ v ∈ S₀.weightPart (⟨ρ.base B.pos, B.wt⟩ : A.Site) :=
  ⟨hnum _ v hv.1, fun i => (hexp i).symm ▸ ρ.app_mem_piece (hv.2 i)⟩

/-- The sections of one weight carried over. -/
def imageApp (B : W.Site) :
    S.toModule.obj.obj B →ₗ[ℂ] (ρ.directImage.obj S₀.toModule).obj.obj B :=
  Submodule.mapQ (S.weightZero B) (S₀.weightZero (⟨ρ.base B.pos, B.wt⟩ : A.Site))
    { toFun := fun v => ⟨_, comp_mem_weightPart ρ S S₀ hexp hnum v.2⟩
      map_add' := fun v w => Subtype.ext (funext fun i => map_add (ρ.app B.pos) (v.1 i) (w.1 i))
      map_smul' := fun r v => Subtype.ext (funext fun i => map_smul (ρ.app B.pos) r (v.1 i)) }
    fun v hv => hden B.pos v.1 hv

/-- **The sheaf of `S` to the direct image of the sheaf of `S₀`.** -/
def imageHom : S.toModule ⟶ ρ.directImage.obj S₀.toModule :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (imageApp ρ S S₀ hexp hnum hden B)
      naturality := fun B B' t => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        LinearMap.ext fun v => by
          by_cases h : B.pos ≤ B'.pos
          · refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i => ?_))
            show ρ.app B'.pos (act t v.1 i) = act (ρ.siteFunctor.map t) (ρ.app B.pos ∘ v.1) i
            rw [act_of_le t h, act_of_le (ρ.siteFunctor.map t) (ρ.base_monotone h)]
            show ρ.app B'.pos (t.1 * W.res h (v.1 i)) =
              ρ.app B'.pos t.1 * A.res (ρ.base_monotone h) (ρ.app B.pos (v.1 i))
            rw [map_mul, ρ.natural h]
          · obtain rfl : t = 0 := Subtype.ext (t.2.2 h)
            rw [Functor.map_zero, Functor.map_zero]
            exact map_zero (imageApp ρ S S₀ hexp hnum hden B') }

theorem imageHom_app_mk (B : W.Site) (v : S.weightPart B) :
    (imageHom ρ S S₀ hexp hnum hden).hom.app B (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨_, comp_mem_weightPart ρ S S₀ hexp hnum v.2⟩ :=
  rfl

variable [Fintype ι] {U : P} {g φ : ι → W.ring U} {η : ℤ} {J : Ideal (W.ring U)}
  {I : Ideal (A.ring (ρ.base U))} {S}

/-- The multiple of a generator by a homogeneous function is a section. -/
theorem IsCyclicBy.smul_mem_weightPart (h : S.IsCyclicBy U g φ η J) {k : ℤ} {r : W.ring U}
    (hr : r ∈ W.piece U (k - η)) : r • g ∈ S.weightPart (⟨U, k⟩ : W.Site) :=
  ⟨Submodule.smul_mem _ _ h.mem_num, fun i => by
    rw [show (⟨U, k⟩ : W.Site).wt - S.exp i = (k - η) + (η - S.exp i) by
      show k - S.exp i = _; ring]
    exact mul_mem_piece hr (h.isHomogeneous i)⟩

/-- **The map is onto** where the generators correspond. -/
theorem surjective_imageHom (h : S.IsCyclicBy U g φ η J)
    (h₀ : S₀.IsCyclicBy (ρ.base U) (ρ.app U ∘ g) (ρ.app U ∘ φ) η I)
    (hρ : Function.Surjective (ρ.app U)) (k : ℤ) :
    Function.Surjective ((imageHom ρ S S₀ hexp hnum hden).hom.app (⟨U, k⟩ : W.Site)) :=
  fun y => by
  let y' : S₀.toModule.obj.obj (⟨ρ.base U, k⟩ : A.Site) := y
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ y'
  obtain ⟨x, hx⟩ := hρ ((ρ.app U ∘ φ) ⬝ᵥ v.1)
  let r := (W.coaction U x).coeff (k - η)
  have hr : ρ.app U r = (ρ.app U ∘ φ) ⬝ᵥ v.1 := by
    rw [ρ.app_coeff, hx, (mem_piece _).1 (h₀.dot_mem_piece v.2.2), coeff_C_mul_T]
    exact if_pos rfl
  refine ⟨Submodule.Quotient.mk
    ⟨r • g, h.smul_mem_weightPart ((mem_piece _).2 ((W.isCoaction U).2 x _))⟩, ?_⟩
  refine (((Submodule.Quotient.eq _).2 ?_).symm).trans hv
  show v.1 - ρ.app U ∘ (r • g) ∈ S₀.den (ρ.base U)
  rw [show ρ.app U ∘ (r • g) = ρ.app U r • (ρ.app U ∘ g) from funext fun i => map_mul _ _ _, hr]
  exact h₀.sub_mem v.1 v.2.1

variable {a : W.ring U} {e : ℤ}

/-- **The map kills only the multiples of the parameter.** -/
theorem exists_map_eq_of_imageHom_eq_zero (h : S.IsCyclicBy U g φ η J)
    (h₀ : S₀.IsCyclicBy (ρ.base U) (ρ.app U ∘ g) (ρ.app U ∘ φ) η I)
    (ha : a ∈ W.piece U e) (hker : ∀ x, ρ.app U x ∈ I → ∃ y, x - a * y ∈ J)
    {j j' : ℤ} (hj : j' + e = j) (x : S.toModule.obj.obj (⟨U, j⟩ : W.Site))
    (hx : (imageHom ρ S S₀ hexp hnum hden).hom.app (⟨U, j⟩ : W.Site) x = 0) :
    ∃ y : S.toModule.obj.obj (⟨U, j'⟩ : W.Site),
      S.toModule.obj.map (Site.homMk le_rfl (show a ∈ W.piece U (j - j') by
        rw [← hj, add_sub_cancel_left]; exact ha)) y = x := by
  obtain ⟨⟨v, hv, hvw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let v₀ : S₀.weightPart (⟨ρ.base U, j⟩ : A.Site) :=
    ⟨ρ.app U ∘ v, comp_mem_weightPart ρ S S₀ hexp hnum (B := (⟨U, j⟩ : W.Site)) ⟨hv, hvw⟩⟩
  have h0 : (Submodule.Quotient.mk v₀ :
      S₀.weightPart (⟨ρ.base U, j⟩ : A.Site) ⧸ S₀.weightZero (⟨ρ.base U, j⟩ : A.Site)) = 0 := hx
  have hx' : ρ.app U ∘ v ∈ S₀.den (ρ.base U) :=
    (Submodule.Quotient.mk_eq_zero (S₀.weightZero (⟨ρ.base U, j⟩ : A.Site)) (x := v₀)).1 h0
  have hI : ρ.app U (φ ⬝ᵥ v) ∈ I := by
    have := h₀.dot_den _ hx'
    rwa [show (ρ.app U ∘ φ) ⬝ᵥ (ρ.app U ∘ v) = ρ.app U (φ ⬝ᵥ v) from
      ((ρ.app U).toRingHom.map_dotProduct φ v).symm] at this
  obtain ⟨y, hy⟩ := hker _ hI
  let r := (W.coaction U y).coeff (j' - η)
  refine ⟨Submodule.Quotient.mk
    ⟨r • g, h.smul_mem_weightPart ((mem_piece _).2 ((W.isCoaction U).2 y _))⟩, ?_⟩
  refine (Submodule.Quotient.eq _).2 ?_
  show act (A := (⟨U, j'⟩ : W.Site)) _ (r • g) - v ∈ S.den U
  rw [act_homMk]
  have hc : φ ⬝ᵥ v - a * r ∈ J := by
    have := h.hasComponents _ hy (j - η)
    rwa [map_sub (W.coaction U), AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      (mem_piece _).1 (h.dot_mem_piece hvw), coeff_C_mul_T, if_pos rfl, coeff_coaction_mul ha,
      show j - η - e = j' - η by omega] at this
  rw [show a • r • g - v = -((φ ⬝ᵥ v - a * r) • g) - (v - (φ ⬝ᵥ v) • g) by
    rw [sub_smul, mul_smul]; abel]
  exact sub_mem (neg_mem (h.smul_mem _ hc)) (h.sub_mem v hv)

/-- **Flatness over the parameter** passes from the ideal to the sheaf. -/
theorem IsCyclicBy.smulExact_tot (h : S.IsCyclicBy U g φ η J) (haa : a * a ∈ J)
    (hflat : ∀ x, a * x ∈ J → ∃ y, x - a * y ∈ J) :
    Function.Exact (fun z : Tot S.toModule U => a • z) fun z => a • z := fun z => by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (h.totEquiv z)
  have key : a • z = 0 ↔ a * x ∈ J := by
    rw [← h.totEquiv.map_eq_zero_iff, map_smul, ← hx, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  show a • z = 0 ↔ _
  rw [key]
  refine ⟨fun hax => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hflat x hax
    refine ⟨h.totEquiv.symm (Ideal.Quotient.mk J y), h.totEquiv.injective ?_⟩
    show h.totEquiv (a • _) = _
    rw [map_smul, LinearEquiv.apply_symm_apply, ← hx, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact (Ideal.Quotient.eq.2 hy).symm
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (h.totEquiv w)
    have e' : Ideal.Quotient.mk J (a * y) = Ideal.Quotient.mk J x := by
      rw [map_mul, hy, hx, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def, ← map_smul]
      exact congrArg h.totEquiv hw
    have := Ideal.mul_mem_left J a ((Ideal.Quotient.eq.1 e'))
    have h2 := _root_.sub_mem (Ideal.mul_mem_right y J haa) this
    rwa [show a * a * y - a * (a * y - x) = a * x by ring] at h2

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
