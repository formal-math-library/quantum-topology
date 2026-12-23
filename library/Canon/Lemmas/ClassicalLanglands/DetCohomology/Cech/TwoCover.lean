import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.Complex
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The Čech complex of two affine opens

Let the affine opens `U₀`, `U₁` cover the curve. Over an affine open `V` of the base the complex
of all affine opens maps to the complex of this cover by evaluating at `U₀`, `U₁`, and the map is
bijective on cohomology for quasi-coherent modules.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.exists_res_sub_res_of_sup_eq`: on an affine scheme a section
  on the overlap of two affine opens covering it is a difference of sections on them.
* `AlgebraicGeometry.DetCohomology.isQuis_toPair`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules}

/-- A section over `T`, multiplied by a power of a function `g`, comes from `R ⊇ T` if over
`D(g)` the two opens agree. -/
theorem exists_pow_smul_eq_res {R T : Y.Opens} (hTR : T ≤ R) (hR : M.IsLocalizingOn R)
    (hT : M.IsLocalizingOn T) (g : Γ(Y, R)) (hg : Y.basicOpen g ≤ T) (y : Γ(M, T)) :
    ∃ (n : ℕ) (x : Γ(M, R)), Y.presheaf.map (homOfLE hTR).op g ^ n • y = M.res hTR x := by
  obtain ⟨n, x, hx⟩ := hR.exists_lift g (M.res hg y)
  let gT : Γ(Y, T) := Y.presheaf.map (homOfLE hTR).op g
  have hD : Y.basicOpen gT ≤ Y.basicOpen g := by
    rw [Y.basicOpen_res]
    exact inf_le_right
  have h0 : M.res (Y.basicOpen_le gT) (gT ^ n • y - M.res hTR x) = 0 := by
    have e := congr(M.res hD $hx)
    rw [res_res, res_smul, res_res] at e
    rw [show ∀ a b : Γ(M, T), M.res (Y.basicOpen_le gT) (a - b) =
      M.res _ a - M.res _ b from fun a b => map_sub _ a b, res_res, res_smul, sub_eq_zero, e]
    congr 1
    simp only [gT, map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
  obtain ⟨m, hm⟩ := hT.exists_torsion gT _ h0
  refine ⟨m + n, g ^ m • x, ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hm
  rw [hm, res_smul, map_pow]

/-- On an affine open covered by two affine opens with affine intersection, a section of a
quasi-coherent module on the intersection is a difference of sections on the two opens. -/
theorem exists_res_sub_res_of_sup_eq [M.IsQuasicoherent] {A P Q : Y.Opens} (hA : IsAffineOpen A)
    (hP : IsAffineOpen P) (hQ : IsAffineOpen Q) (hPQ : IsAffineOpen (P ⊓ Q)) (hsup : P ⊔ Q = A)
    (y : Γ(M, P ⊓ Q)) :
    ∃ (a : Γ(M, P)) (b : Γ(M, Q)), M.res inf_le_left a - M.res inf_le_right b = y := by
  have hle : P ⊓ Q ≤ A := inf_le_left.trans (le_sup_left.trans hsup.le)
  let ρ {B : Y.Opens} (h : B ≤ A) : Γ(Y, A) →+* Γ(Y, B) :=
    (Y.presheaf.map (homOfLE h).op).hom
  let I : Ideal Γ(Y, A) :=
    { carrier := {g | ∃ (a : Γ(M, P)) (b : Γ(M, Q)),
        M.res inf_le_left a - M.res inf_le_right b = ρ hle g • y}
      zero_mem' := ⟨0, 0, by simp [res]⟩
      add_mem' := by
        rintro g h ⟨a, b, hab⟩ ⟨a', b', hab'⟩
        refine ⟨a + a', b + b', ?_⟩
        rw [map_add, add_smul, ← hab, ← hab']
        simp only [res, map_add]
        abel
      smul_mem' := by
        rintro c g ⟨a, b, hab⟩
        refine ⟨ρ (le_sup_left.trans hsup.le) c • a, ρ (le_sup_right.trans hsup.le) c • b, ?_⟩
        rw [smul_eq_mul, map_mul, mul_smul, ← hab, smul_sub, res_smul, res_smul]
        simp only [ρ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          homOfLE_comp] }
  have hres : ∀ {B C : Y.Opens} (h : C ≤ B) (h' : B ≤ A) (g : Γ(Y, A)),
      Y.presheaf.map (homOfLE h).op (ρ h' g) = ρ (h.trans h') g := fun h h' g => by
    simp only [ρ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  suffices hI : I.radical = ⊤ by
    obtain ⟨a, b, hab⟩ : (1 : Γ(Y, A)) ∈ I := by
      rw [Ideal.radical_eq_top] at hI
      exact hI ▸ Submodule.mem_top
    exact ⟨a, b, by rwa [map_one, one_smul] at hab⟩
  rw [← Ideal.span_eq I.radical, ← hA.self_le_iSup_basicOpen_iff]
  intro x hx
  rcases (show x ∈ P ⊔ Q from hsup.ge hx) with hxP | hxQ
  · obtain ⟨g, hgP, hxg⟩ := hA.exists_basicOpen_le ⟨x, hxP⟩ hx
    refine Opens.mem_iSup.2 ⟨⟨g, ?_⟩, hxg⟩
    obtain ⟨n, b, hb⟩ := exists_pow_smul_eq_res (inf_le_right : P ⊓ Q ≤ Q)
      (isLocalizingOn_of_isAffineOpen hQ) (isLocalizingOn_of_isAffineOpen hPQ)
      (ρ (le_sup_right.trans hsup.le) g) (by
        rw [Y.basicOpen_res]
        exact le_inf (inf_le_right.trans hgP) inf_le_left) y
    refine ⟨n, 0, -b, ?_⟩
    rw [hres] at hb
    rw [map_pow, hb]
    simp [res]
  · obtain ⟨g, hgQ, hxg⟩ := hA.exists_basicOpen_le ⟨x, hxQ⟩ hx
    refine Opens.mem_iSup.2 ⟨⟨g, ?_⟩, hxg⟩
    obtain ⟨n, a, ha⟩ := exists_pow_smul_eq_res (inf_le_left : P ⊓ Q ≤ P)
      (isLocalizingOn_of_isAffineOpen hP) (isLocalizingOn_of_isAffineOpen hPQ)
      (ρ (le_sup_left.trans hsup.le) g) (by
        rw [Y.basicOpen_res]
        exact le_inf inf_le_left (inf_le_right.trans hgQ)) y
    refine ⟨n, a, 0, ?_⟩
    rw [hres] at ha
    rw [map_pow, ha]
    simp [res]

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules} {V : S.left.Opens}

/-- The product of two affine opens is affine. -/
theorem isAffineOpen_box {U : X.Opens} (hU : IsAffineOpen U) {V : S.left.Opens}
    (hV : IsAffineOpen V) : IsAffineOpen (box f S U V) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  let p : pullback (U.ι ≫ f) (V.ι ≫ S.hom) ⟶ Total f S :=
    pullback.map _ _ _ _ U.ι V.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  convert isAffineOpen_opensRange p
  ext x
  simp [p, box, Scheme.Pullback.range_map]

theorem box_inf (U U' : X.Opens) : box f S (U ⊓ U') V = box f S U V ⊓ box f S U' V :=
  Opens.ext (Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩)

variable (E V) (U₀ U₁ : X.Opens)

/-- The Čech differential of two opens. -/
def pairDiff : Γ(E, box f S U₀ V) × Γ(E, box f S U₁ V) →ₗ[Γ(S.left, V)]
    Γ(E, box f S (U₀ ⊓ U₁) V) :=
  (resBox inf_le_right).comp (LinearMap.snd _ _ _) -
    (resBox inf_le_left).comp (LinearMap.fst _ _ _)

/-- Evaluation at two affine opens. -/
def toPair (U₀ U₁ : X.affineOpens) : Square (cechDiff E V) (pairDiff E V U₀.1 U₁.1) where
  φ₀ := (LinearMap.proj U₀).prod (LinearMap.proj U₁)
  φ₁ := (LinearMap.proj U₁).comp ((LinearMap.proj U₀).comp (cocycles E V).subtype)
  comm _ := rfl

variable {E V} {U₀ U₁ : X.Opens}

/-- Sections on `U × V` are determined by their restrictions to a cover of `U`. -/
theorem eq_of_resBox_eq (hcov : U₀ ⊔ U₁ = ⊤) {U : X.Opens} {x y : Γ(E, box f S U V)}
    (h₀ : resBox (inf_le_left : U ⊓ U₀ ≤ U) x = resBox (inf_le_left : U ⊓ U₀ ≤ U) y)
    (h₁ : resBox (inf_le_left : U ⊓ U₁ ≤ U) x = resBox (inf_le_left : U ⊓ U₁ ≤ U) y) :
    x = y := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨E.presheaf, E.isSheaf⟩
    (fun b : ULift.{u} Bool => box f S (U ⊓ bif b.down then U₁ else U₀) V) (box f S U V)
    (fun b => homOfLE (box_mono inf_le_left le_rfl)) (fun z hz => Opens.mem_iSup.2 ?_) x y ?_
  · rcases (show pullback.fst f S.hom z ∈ U₀ ⊔ U₁ from hcov ▸ trivial) with h | h
    · exact ⟨⟨false⟩, ⟨hz.1, h⟩, hz.2⟩
    · exact ⟨⟨true⟩, ⟨hz.1, h⟩, hz.2⟩
  · rintro ⟨_ | _⟩
    exacts [h₀, h₁]

/-- Sections agreeing on the overlap glue. -/
theorem exists_glue (hcov : U₀ ⊔ U₁ = ⊤) {U : X.Opens} (x₀ : Γ(E, box f S (U ⊓ U₀) V))
    (x₁ : Γ(E, box f S (U ⊓ U₁) V))
    (h : resBox (le_inf inf_le_left (inf_le_right.trans inf_le_left) : U ⊓ (U₀ ⊓ U₁) ≤ U ⊓ U₀) x₀ =
      resBox (le_inf inf_le_left (inf_le_right.trans inf_le_right) : U ⊓ (U₀ ⊓ U₁) ≤ U ⊓ U₁) x₁) :
    ∃ x : Γ(E, box f S U V), resBox (inf_le_left : U ⊓ U₀ ≤ U) x = x₀ ∧
      resBox (inf_le_left : U ⊓ U₁ ≤ U) x = x₁ := by
  have hle₀ : box f S (U ⊓ U₀) V ⊓ box f S (U ⊓ U₁) V ≤ box f S (U ⊓ (U₀ ⊓ U₁)) V :=
    fun z hz => ⟨⟨hz.1.1.1, hz.1.1.2, hz.2.1.2⟩, hz.1.2⟩
  let s : ∀ b : ULift.{u} Bool, Γ(E, box f S (U ⊓ bif b.down then U₁ else U₀) V)
    | ⟨false⟩ => x₀
    | ⟨true⟩ => x₁
  obtain ⟨x, hx, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨E.presheaf, E.isSheaf⟩
    (fun b : ULift.{u} Bool => box f S (U ⊓ bif b.down then U₁ else U₀) V) (box f S U V)
    (fun b => homOfLE (box_mono inf_le_left le_rfl))
    (fun z hz => Opens.mem_iSup.2 (by
      rcases (show pullback.fst f S.hom z ∈ U₀ ⊔ U₁ from hcov ▸ trivial) with h | h
      · exact ⟨⟨false⟩, ⟨hz.1, h⟩, hz.2⟩
      · exact ⟨⟨true⟩, ⟨hz.1, h⟩, hz.2⟩))
    s (by
      rintro ⟨_ | _⟩ ⟨_ | _⟩
      · rfl
      · have := congrArg (resSec E hle₀) h
        simp only [resBox, LinearMap.coe_mk, AddHom.coe_mk, resSec_resSec] at this
        exact this
      · have := congrArg (resSec E (fun z hz => hle₀ ⟨hz.2, hz.1⟩ :
          box f S (U ⊓ U₁) V ⊓ box f S (U ⊓ U₀) V ≤ box f S (U ⊓ (U₀ ⊓ U₁)) V)) h
        simp only [resBox, LinearMap.coe_mk, AddHom.coe_mk, resSec_resSec] at this
        exact this.symm
      · rfl)
  exact ⟨x, hx ⟨false⟩, hx ⟨true⟩⟩

/-- The cocycle condition on an open of a triple intersection. -/
theorem IsCocycle.resBox_add {s : Cochain₁ E V} (hs : IsCocycle s) (A B C : X.affineOpens)
    {W : X.Opens} (hA : W ≤ A.1) (hB : W ≤ B.1) (hC : W ≤ C.1) :
    resBox (le_inf hA hC) (s A C) = resBox (le_inf hA hB) (s A B) +
      resBox (le_inf hB hC) (s B C) := by
  have e := congrArg (resSec E (box_mono (U' := W) (le_inf (le_inf hA hB) hC) le_rfl)) (hs A B C)
  simp only [map_add, resSec_resSec] at e
  exact e

theorem resBox_differential (c : Cochain₀ E V) (A B : X.affineOpens) {W : X.Opens}
    (h : W ≤ A.1 ⊓ B.1) :
    resBox h (differential c A B) =
      resBox (h.trans inf_le_right) (c B) - resBox (h.trans inf_le_left) (c A) := by
  simp only [differential, resBox, LinearMap.coe_mk, AddHom.coe_mk, map_sub, resSec_resSec]

/-- For a quasi-coherent module and an affine `V` the comparison is bijective on cohomology. -/
theorem isQuis_toPair [IsSeparated f] [E.IsQuasicoherent] (hV : IsAffineOpen V)
    (U₀ U₁ : X.affineOpens) (hcov : U₀.1 ⊔ U₁.1 = ⊤) : (toPair E V U₀ U₁).IsQuis := by
  refine ⟨fun c hc hc' => ?_, fun p hp => ?_, fun y p hy => ?_, fun y => ?_⟩
  · have hd : ∀ A B, differential c A B = 0 := fun A B =>
      congrFun (congrFun (congrArg Subtype.val hc) A) B
    have h₀ : c U₀ = 0 := congrArg Prod.fst hc'
    have h₁ : c U₁ = 0 := congrArg Prod.snd hc'
    have key : ∀ (A B : X.affineOpens), c A = 0 →
        resBox (inf_le_left : B.1 ⊓ A.1 ≤ B.1) (c B) = resBox inf_le_left 0 := fun A B hA => by
      have e := resBox_differential c A B (le_inf inf_le_right inf_le_left : B.1 ⊓ A.1 ≤ _)
      rw [hd, map_zero, hA, map_zero, sub_zero] at e
      rw [← e, map_zero]
    exact funext fun U => eq_of_resBox_eq hcov (key U₀ U h₀) (key U₁ U h₁)
  · replace hp : resBox inf_le_right p.2 - resBox inf_le_left p.1 = 0 := hp
    choose c hc₀ hc₁ using fun U : X.affineOpens => exists_glue hcov
      (resBox (inf_le_right : U.1 ⊓ U₀.1 ≤ U₀.1) p.1)
      (resBox (inf_le_right : U.1 ⊓ U₁.1 ≤ U₁.1) p.2) (by
        have e := congrArg (resBox (inf_le_right : U.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ _)) hp
        rw [map_sub, map_zero, sub_eq_zero] at e
        simp only [resBox_resBox] at e ⊢
        exact e.symm)
    refine ⟨c, Subtype.ext (funext₂ fun A B => eq_of_resBox_eq hcov ?_ ?_), Prod.ext ?_ ?_⟩
    · rw [coe_cechDiff, resBox_differential]
      have eA := congrArg (resBox (inf_le_inf_right _ inf_le_left :
        A.1 ⊓ B.1 ⊓ U₀.1 ≤ A.1 ⊓ U₀.1)) (hc₀ A)
      have eB := congrArg (resBox (inf_le_inf_right _ inf_le_right :
        A.1 ⊓ B.1 ⊓ U₀.1 ≤ B.1 ⊓ U₀.1)) (hc₀ B)
      simp only [resBox_resBox] at eA eB
      rw [eA, eB, sub_self, Submodule.coe_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
    · rw [coe_cechDiff, resBox_differential]
      have eA := congrArg (resBox (inf_le_inf_right _ inf_le_left :
        A.1 ⊓ B.1 ⊓ U₁.1 ≤ A.1 ⊓ U₁.1)) (hc₁ A)
      have eB := congrArg (resBox (inf_le_inf_right _ inf_le_right :
        A.1 ⊓ B.1 ⊓ U₁.1 ≤ B.1 ⊓ U₁.1)) (hc₁ B)
      simp only [resBox_resBox] at eA eB
      rw [eA, eB, sub_self, Submodule.coe_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
    · refine eq_of_resBox_eq hcov (hc₀ U₀) ((hc₁ U₀).trans ?_)
      have e := congrArg (resBox (le_rfl : U₀.1 ⊓ U₁.1 ≤ _)) (sub_eq_zero.1 hp)
      simpa only [resBox_resBox] using e
    · refine eq_of_resBox_eq hcov ((hc₀ U₁).trans ?_) (hc₁ U₁)
      have e := congrArg (resBox (inf_comm U₁.1 U₀.1).le) (sub_eq_zero.1 hp)
      simpa only [resBox_resBox] using e.symm
  · obtain ⟨s, hs⟩ := y
    replace hy : s U₀ U₁ = resBox inf_le_right p.2 - resBox inf_le_left p.1 := hy
    choose c hc₀ hc₁ using fun U : X.affineOpens => exists_glue hcov
      (resBox (inf_le_right : U.1 ⊓ U₀.1 ≤ U₀.1) p.1 +
        resBox (le_inf inf_le_right inf_le_left : U.1 ⊓ U₀.1 ≤ _) (s U₀ U))
      (resBox (inf_le_right : U.1 ⊓ U₁.1 ≤ U₁.1) p.2 +
        resBox (le_inf inf_le_right inf_le_left : U.1 ⊓ U₁.1 ≤ _) (s U₁ U)) (by
        have hle : U.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ U₀.1 ⊓ U₁.1 := inf_le_right
        have e := hs.resBox_add U₀ U₁ U (hle.trans inf_le_left) (hle.trans inf_le_right)
          inf_le_left
        have e' := congrArg (resBox hle) hy
        simp only [map_sub, map_add, resBox_resBox] at e' ⊢
        rw [e, e']
        abel)
    refine ⟨c, Subtype.ext (funext₂ fun A B => eq_of_resBox_eq hcov ?_ ?_)⟩
    · rw [coe_cechDiff, resBox_differential]
      have eA := congrArg (resBox (inf_le_inf_right _ inf_le_left :
        A.1 ⊓ B.1 ⊓ U₀.1 ≤ A.1 ⊓ U₀.1)) (hc₀ A)
      have eB := congrArg (resBox (inf_le_inf_right _ inf_le_right :
        A.1 ⊓ B.1 ⊓ U₀.1 ≤ B.1 ⊓ U₀.1)) (hc₀ B)
      simp only [map_add, resBox_resBox] at eA eB
      rw [eA, eB, hs.resBox_add U₀ A B inf_le_right (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right)]
      abel
    · rw [coe_cechDiff, resBox_differential]
      have eA := congrArg (resBox (inf_le_inf_right _ inf_le_left :
        A.1 ⊓ B.1 ⊓ U₁.1 ≤ A.1 ⊓ U₁.1)) (hc₁ A)
      have eB := congrArg (resBox (inf_le_inf_right _ inf_le_right :
        A.1 ⊓ B.1 ⊓ U₁.1 ≤ B.1 ⊓ U₁.1)) (hc₁ B)
      simp only [map_add, resBox_resBox] at eA eB
      rw [eA, eB, hs.resBox_add U₁ A B inf_le_right (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right)]
      abel
  · have : IsSeparated (terminal.from X) := by
      rw [Subsingleton.elim (terminal.from X) (f ≫ terminal.from _)]
      infer_instance
    have hUi : ∀ A B : X.affineOpens, IsAffineOpen (A.1 ⊓ B.1) := fun A B => A.2.inf B.2
    have H : ∀ U : X.affineOpens, ∃ (a : Γ(E, box f S (U.1 ⊓ U₁.1) V))
        (b : Γ(E, box f S (U.1 ⊓ U₀.1) V)),
        resBox (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
          U.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ U.1 ⊓ U₁.1) a -
        resBox (le_inf inf_le_left (inf_le_right.trans inf_le_left) :
          U.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ U.1 ⊓ U₀.1) b =
        resBox (inf_le_right : U.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ _) y := by
      intro U
      have hT : box f S (U.1 ⊓ U₁.1) V ⊓ box f S (U.1 ⊓ U₀.1) V ≤
          box f S (U.1 ⊓ (U₀.1 ⊓ U₁.1)) V := fun z hz => ⟨⟨hz.1.1.1, hz.2.1.2, hz.1.1.2⟩, hz.1.2⟩
      have hT' : box f S (U.1 ⊓ (U₀.1 ⊓ U₁.1)) V ≤
          box f S (U.1 ⊓ U₁.1) V ⊓ box f S (U.1 ⊓ U₀.1) V :=
        le_inf (box_mono (le_inf inf_le_left (inf_le_right.trans inf_le_right)) le_rfl)
          (box_mono (le_inf inf_le_left (inf_le_right.trans inf_le_left)) le_rfl)
      obtain ⟨a, b, hab⟩ := Scheme.Modules.exists_res_sub_res_of_sup_eq
        (isAffineOpen_box (f := f) U.2 hV) (isAffineOpen_box (hUi U U₁) hV)
        (isAffineOpen_box (hUi U U₀) hV)
        (by
          rw [← box_inf]
          exact isAffineOpen_box ((hUi U U₁).inf (hUi U U₀)) hV)
        (le_antisymm (sup_le (box_mono inf_le_left le_rfl) (box_mono inf_le_left le_rfl))
          fun z hz => by
            rcases (show pullback.fst f S.hom z ∈ U₀.1 ⊔ U₁.1 from hcov ▸ trivial) with h | h
            exacts [Or.inr ⟨⟨hz.1, h⟩, hz.2⟩, Or.inl ⟨⟨hz.1, h⟩, hz.2⟩])
        (resSec E hT (resBox inf_le_right y))
      refine ⟨a, b, ?_⟩
      have e := congrArg (resSec E hT') hab
      simp only [map_sub, resSec_resSec] at e
      exact e.trans (DFunLike.congr_fun (congrArg ConcreteCategory.hom (E.presheaf.map_id _)) _)
    choose a b hab using H
    choose s hs₀ hs₁ using fun A B : X.affineOpens => exists_glue hcov
      (resBox (inf_le_inf_right _ inf_le_left : A.1 ⊓ B.1 ⊓ U₀.1 ≤ A.1 ⊓ U₀.1) (b A) -
        resBox (inf_le_inf_right _ inf_le_right : A.1 ⊓ B.1 ⊓ U₀.1 ≤ B.1 ⊓ U₀.1) (b B))
      (resBox (inf_le_inf_right _ inf_le_left : A.1 ⊓ B.1 ⊓ U₁.1 ≤ A.1 ⊓ U₁.1) (a A) -
        resBox (inf_le_inf_right _ inf_le_right : A.1 ⊓ B.1 ⊓ U₁.1 ≤ B.1 ⊓ U₁.1) (a B)) (by
        have eA := congrArg (resBox (inf_le_inf_right _ inf_le_left :
          A.1 ⊓ B.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ A.1 ⊓ (U₀.1 ⊓ U₁.1))) (hab A)
        have eB := congrArg (resBox (inf_le_inf_right _ inf_le_right :
          A.1 ⊓ B.1 ⊓ (U₀.1 ⊓ U₁.1) ≤ B.1 ⊓ (U₀.1 ⊓ U₁.1))) (hab B)
        simp only [map_sub, resBox_resBox] at eA eB ⊢
        have := eA.trans eB.symm
        rw [sub_eq_sub_iff_sub_eq_sub] at this
        exact this.symm)
    have hsc : IsCocycle s := fun A B C => by
      have key : ∀ (A' B' : X.affineOpens) {W : X.Opens} (h : W ≤ A'.1 ⊓ B'.1),
          resBox (inf_le_inf_right U₀.1 h : W ⊓ U₀.1 ≤ _)
              (resBox (inf_le_left : A'.1 ⊓ B'.1 ⊓ U₀.1 ≤ _) (s A' B')) =
            resBox (inf_le_inf_right U₀.1 (h.trans inf_le_left) : W ⊓ U₀.1 ≤ _) (b A') -
              resBox (inf_le_inf_right U₀.1 (h.trans inf_le_right) : W ⊓ U₀.1 ≤ _) (b B') := by
        intro A' B' W h
        rw [hs₀, map_sub, resBox_resBox, resBox_resBox]
      have key' : ∀ (A' B' : X.affineOpens) {W : X.Opens} (h : W ≤ A'.1 ⊓ B'.1),
          resBox (inf_le_inf_right U₁.1 h : W ⊓ U₁.1 ≤ _)
              (resBox (inf_le_left : A'.1 ⊓ B'.1 ⊓ U₁.1 ≤ _) (s A' B')) =
            resBox (inf_le_inf_right U₁.1 (h.trans inf_le_left) : W ⊓ U₁.1 ≤ _) (a A') -
              resBox (inf_le_inf_right U₁.1 (h.trans inf_le_right) : W ⊓ U₁.1 ≤ _) (a B') := by
        intro A' B' W h
        rw [hs₁, map_sub, resBox_resBox, resBox_resBox]
      have hAB : A.1 ⊓ B.1 ⊓ C.1 ≤ A.1 ⊓ B.1 := inf_le_left
      have hBC : A.1 ⊓ B.1 ⊓ C.1 ≤ B.1 ⊓ C.1 :=
        le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have hAC : A.1 ⊓ B.1 ⊓ C.1 ≤ A.1 ⊓ C.1 :=
        le_inf (inf_le_left.trans inf_le_left) inf_le_right
      show resBox hAC (s A C) = resBox hAB (s A B) + resBox hBC (s B C)
      refine eq_of_resBox_eq hcov ?_ ?_
      · have e₁ := key A B hAB
        have e₂ := key B C hBC
        have e₃ := key A C hAC
        simp only [map_add, resBox_resBox] at e₁ e₂ e₃ ⊢
        rw [e₁, e₂, e₃]
        abel
      · have e₁ := key' A B hAB
        have e₂ := key' B C hBC
        have e₃ := key' A C hAC
        simp only [map_add, resBox_resBox] at e₁ e₂ e₃ ⊢
        rw [e₁, e₂, e₃]
        abel
    have h01 : U₀.1 ⊓ U₁.1 ≤ U₀.1 ⊓ U₁.1 ⊓ U₀.1 := le_inf le_rfl inf_le_left
    have hU₁ : U₀.1 ⊓ U₁.1 ≤ U₁.1 ⊓ (U₀.1 ⊓ U₁.1) := le_inf inf_le_right le_rfl
    refine ⟨⟨s, hsc⟩, (resBox (le_inf le_rfl le_rfl) (b U₀), resBox (le_inf le_rfl le_rfl) (a U₁)),
      ?_⟩
    show y = s U₀ U₁ + (resBox inf_le_right
        (resBox (le_inf le_rfl le_rfl : U₁.1 ≤ U₁.1 ⊓ U₁.1) (a U₁)) -
      resBox inf_le_left (resBox (le_inf le_rfl le_rfl : U₀.1 ≤ U₀.1 ⊓ U₀.1) (b U₀)))
    have e := congrArg (resBox h01) (hs₀ U₀ U₁)
    have e' := congrArg (resBox hU₁) (hab U₁)
    simp only [map_sub, resBox_resBox] at e e' ⊢
    rw [show resBox _ (s U₀ U₁) = s U₀ U₁ from
      DFunLike.congr_fun (congrArg ConcreteCategory.hom (E.presheaf.map_id _)) _] at e
    rw [show resBox _ y = y from
      DFunLike.congr_fun (congrArg ConcreteCategory.hom (E.presheaf.map_id _)) _] at e'
    rw [e]
    nth_rw 1 [← e']
    abel

end DetCohomology

end AlgebraicGeometry
