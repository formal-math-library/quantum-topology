/-
Extensions between the sheaves of the two components of a crossing.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleExtension
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingHoms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusFunctions
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Extensions

/-!
# Extensions between the sheaves of the two components of a crossing

An extension of `Q` by the twist of `O_Δ` has on every open a function: what `q` times a lift of
the generator of `Q` is in `O_Δ`, modulo the multiples of `q`.  These functions agree on the part
of the diagonal over the correspondence of the cap, so they are one number, and the sheaf
`O_Z ⊗ E^∨ ⊗ E'` has the number one.  So a nonsplit extension is isomorphic to this sheaf, as
needed for the third Reidemeister move of Cautis and Kamnitzer.

## Main results

* `CautisKamnitzer.nonempty_iso_twistedCrossingSheaf`
* `CautisKamnitzer.nonempty_iso_of_nonsplit_crossing`: in the derived category.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram Subquotient Matrix
open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The structure sheaf of the diagonal twisted by the weight `-d`. -/
abbrev shiftedDiagonal : (crossingProduct hn d w).Modules :=
  ((crossingProduct hn d w).twist (-d)).obj (diagonalSheaf hn d w)

/-- The ideal of the part of the diagonal over the correspondence of the cap. -/
abbrev capDiagonalIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Ideal ((crossingProduct hn d w).ring U) :=
  locusIdeal hn hn
    (fun A _ K L => K = L ∧ L.member (i + 2) = (L.member i).comap (shift A N)) U

/-- The ideal of the intersection of the two components lies in the sum of theirs. -/
theorem capDiagonalIdeal_le (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    capDiagonalIdeal hn d w i U ≤ diagonalIdeal hn d w U ⊔ capComponentIdeal hn d w i U := by
  intro x hx
  let J : Ideal (chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2) :=
    locusIdeal hn hn (fun _ _ M M' => M = M') U ⊔ locusIdeal hn hn (capCrossRel N (n + 2) i) U
  let π := Ideal.Quotient.mkₐ ℂ J
  have hπ' : ∀ y, π y = 0 → y ∈ J := fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy
  have hπ : ∀ y ∈ J, π y = 0 := fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 hy
  have hD := (forall_mem_locusIdeal_iff (ha := hn) (hb := hn) (Rel := fun _ _ M M' => M = M')
    (fun A _ K L s t hs ht => exists_ideal_eq A K L s t hs ht) U
      (A := (chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2) ⧸ J) π).1
      fun y hy => hπ y ((le_sup_left : locusIdeal hn hn (fun _ _ M M' => M = M') U ≤ J) hy)
  have hV := (forall_mem_locusIdeal_iff (ha := hn) (hb := hn) (Rel := capCrossRel N (n + 2) i)
    (fun A _ K L s t hs ht => exists_ideal_capCross i A K L s t hs ht) U
      (A := (chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2) ⧸ J) π).1
        fun y hy => hπ y ((le_sup_right : locusIdeal hn hn (capCrossRel N (n + 2) i) U ≤ J) hy)
  have key : ∀ (A : Type) [CommRing A] (K L : Chain A N (n + 2)), K = L →
      capCrossRel N (n + 2) i A K L →
        K = L ∧ L.member (i + 2) = (L.member i).comap (shift A N) := by
    rintro A _ K _ rfl h
    exact ⟨rfl, K.member_eq_comap_of_le K (by omega) (by omega) (by omega) h.2⟩
  have hx' : x ∈ locusIdeal hn hn
      (fun A _ K L => K = L ∧ L.member (i + 2) = (L.member i).comap (shift A N)) U := hx
  have h0 := hx' ((chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2) ⧸ J) π
  have hkk := key _ _ _ hD hV
  have h1 : π x = 0 := h0 hkk
  exact hπ' x h1

/-- The ideal of the diagonal vanishes on the intersection of the two components. -/
theorem diagonalIdeal_le (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    diagonalIdeal hn d w U ≤ capDiagonalIdeal hn d w i U :=
  fun _ hx A _ _ φ hφ => hx A φ hφ.1

/-- The ideal of the component over the cap vanishes on the intersection of the two. -/
theorem capComponentIdeal_le (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    capComponentIdeal hn d w i U ≤ capDiagonalIdeal hn d w i U := by
  intro x hx A _ _ φ hφ
  obtain ⟨h₁, h₂⟩ := hφ
  refine hx A φ ⟨?_, ?_⟩
  · rw [h₁]
    exact CrossRel.refl _ _
  · rw [h₁, h₂]
    exact Submodule.map_comap_le _ _

/-- A section of the twist of `O_Δ`. -/
def shiftedSection (A : (crossingProduct hn d w).Site) (x : (crossingProduct hn d w).ring A.pos)
    (hx : x ∈ (crossingProduct hn d w).piece A.pos (A.wt - -d)) :
    (shiftedDiagonal hn d w).obj.obj A :=
  sectionOf (I := diagonalIdeal hn d w)
    (hI := fun h x hx => res_mem_locusIdeal hn hn _ h x hx)
    ((GradedRingDiagram.Site.shiftWeight (-d)).obj A) x hx

/-- Every section of the twist of `O_Δ` is one of a function. -/
theorem exists_eq_shiftedSection {A : (crossingProduct hn d w).Site}
    (m : (shiftedDiagonal hn d w).obj.obj A) : ∃ x hx, m = shiftedSection hn d w A x hx :=
  exists_eq_sectionOf (I := diagonalIdeal hn d w)
    (hI := fun h x hx => res_mem_locusIdeal hn hn _ h x hx) m

/-- The image of a section under a morphism. -/
theorem map_shiftedSection {A B : (crossingProduct hn d w).Site} (t : A ⟶ B)
    (h : A.pos ≤ B.pos) {x : (crossingProduct hn d w).ring A.pos}
    (hx : x ∈ (crossingProduct hn d w).piece A.pos (A.wt - -d)) :
    (shiftedDiagonal hn d w).obj.map t (shiftedSection hn d w A x hx) =
      shiftedSection hn d w B (t.1 * (crossingProduct hn d w).res h x) (by
        rw [show B.wt - -d = (B.wt - A.wt) + (A.wt - -d) by ring]
        exact mul_mem_piece t.2.1 (res_mem_piece h hx)) :=
  map_sectionOf (I := diagonalIdeal hn d w)
    (hI := fun h x hx => res_mem_locusIdeal hn hn _ h x hx)
    ((GradedRingDiagram.Site.shiftWeight (-d)).map t) h

/-- Two functions give one section when they agree on the diagonal. -/
theorem shiftedSection_eq_iff {A : (crossingProduct hn d w).Site}
    {x y : (crossingProduct hn d w).ring A.pos}
    (hx : x ∈ (crossingProduct hn d w).piece A.pos (A.wt - -d))
    (hy : y ∈ (crossingProduct hn d w).piece A.pos (A.wt - -d)) :
    shiftedSection hn d w A x hx = shiftedSection hn d w A y hy ↔
      x - y ∈ diagonalIdeal hn d w A.pos :=
  sectionOf_eq_iff

/-- An arrow of a function vanishing on the diagonal kills the twist of `O_Δ`. -/
theorem map_eq_zero_of_mem_diagonalIdeal {A B : (crossingProduct hn d w).Site} (t : A ⟶ B)
    (h : A.pos ≤ B.pos) (ht : t.1 ∈ diagonalIdeal hn d w B.pos)
    (m : (shiftedDiagonal hn d w).obj.obj A) : (shiftedDiagonal hn d w).obj.map t m = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_shiftedSection hn d w m
  exact (map_shiftedSection hn d w t h hx).trans ((Submodule.Quotient.mk_eq_zero _).2
    ((mem_den_diagonalData_iff hn d w _).2 (Ideal.mul_mem_right _ _ ht)))

/-- A homogeneous function is an arrow out of every weight that it connects. -/
theorem exists_hom_coe_eq {U : ChartSet (n + 2) × ChartSet (n + 2)} {l : ℤ}
    {B : (crossingProduct hn d w).Site} (h : U ≤ B.pos) {a : (crossingProduct hn d w).ring B.pos}
    (ha : a ∈ (crossingProduct hn d w).piece B.pos (B.wt - l)) :
    ∃ t : (⟨U, l⟩ : (crossingProduct hn d w).Site) ⟶ B, t.1 = a :=
  ⟨Site.homMk h ha, rfl⟩

/-- A composite with an arrow inside one open multiplies. -/
theorem comp_coe_same {U : ChartSet (n + 2) × ChartSet (n + 2)} {l m : ℤ}
    {A : (crossingProduct hn d w).Site} (a : A ⟶ (⟨U, l⟩ : (crossingProduct hn d w).Site))
    (b : (⟨U, l⟩ : (crossingProduct hn d w).Site) ⟶ ⟨U, m⟩) : (a ≫ b).1 = a.1 * b.1 :=
  (Site.comp_coe_eq a b le_rfl).trans
    (congrArg (fun z => z * b.1) ((crossingProduct hn d w).res_self U a.1))

/-- Two composites agree when their functions do. -/
theorem comp_eq_comp {A B C D : (crossingProduct hn d w).Site} (a : A ⟶ B) (b : B ⟶ D)
    (a' : A ⟶ C) (b' : C ⟶ D) (hB : B.pos ≤ D.pos) (hC : C.pos ≤ D.pos)
    (h : (crossingProduct hn d w).res hB a.1 * b.1 =
      (crossingProduct hn d w).res hC a'.1 * b'.1) : a ≫ b = a' ≫ b' :=
  Subtype.ext ((Site.comp_coe_eq a b hB).trans (h.trans (Site.comp_coe_eq a' b' hC).symm))

namespace IsCrossingBasis

variable {U : ChartSet (n + 2) × ChartSet (n + 2)} {c e : Fin 2 × Fin N → chartOverlap hn U.1}
  {c' e' : Fin 2 × Fin N → chartOverlap hn U.2} {η η' : ℤ}
  (h : IsCrossingBasis hn d w i U c e c' e' η η')
variable {hn d w i}
include h

/-- The generator of `Q`. -/
def genSection : (capComponentSheaf hn d w i).obj.obj
    (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) :=
  Submodule.Quotient.mk
    ⟨crossingGen hn d w U c e', h.isTrivialisedBy.mem_num, h.isTrivialisedBy.isHomogeneous⟩

/-- The arrow of `q` out of the weight of the generator. -/
def capArrow : (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) ⟶ ⟨U, -d⟩ :=
  Site.homMk le_rfl (a := capFactor hn d w U c' e) (by
    have := h.capFactor_mem_piece
    rwa [show η - d - η' = -d - (-η + η') by ring] at this)

/-- Every section of `Q` is a multiple of the generator, by the value of the form on it. -/
theorem map_genSection {k : ℤ}
    (v : (capComponentData hn d w i).weightPart (⟨U, k⟩ : (crossingProduct hn d w).Site)) :
    (capComponentSheaf hn d w i).obj.map
        (Site.homMk (A := (⟨U, k⟩ : (crossingProduct hn d w).Site)) le_rfl
          (h.isTrivialisedBy.dot_mem_piece v.2.2)) h.genSection = Submodule.Quotient.mk v := by
  refine (Submodule.Quotient.eq _).2 ?_
  show act (Site.homMk (A := (⟨U, k⟩ : (crossingProduct hn d w).Site)) le_rfl
    (h.isTrivialisedBy.dot_mem_piece v.2.2) : (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) ⟶ _)
      (crossingGen hn d w U c e') - v.1 ∈ (capComponentData hn d w i).den U
  rw [act_homMk, ← neg_sub]
  exact neg_mem (Submodule.mem_sup_left (h.isTrivialisedBy.sub_mem v.1 v.2.1))

/-- An arrow killing the generator is a function vanishing on the component over the cap. -/
theorem mem_capComponentIdeal_of_map_genSection {B : (crossingProduct hn d w).Site}
    (r : (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) ⟶ B) (hUV : U ≤ B.pos)
    (hr : (capComponentSheaf hn d w i).obj.map r h.genSection = 0) :
    r.1 ∈ capComponentIdeal hn d w i B.pos := by
  have hd : act r (crossingGen hn d w U c e') ∈ (capComponentData hn d w i).den B.pos :=
    (Submodule.Quotient.mk_eq_zero ((capComponentData hn d w i).weightZero B)).1 hr
  have hV := h.res hn d w i hUV
  rw [act_of_le r hUV, res_crossingGen hn d w hUV] at hd
  have := (hV.mem_den_capComponentData_iff hn d w i
    (Submodule.smul_mem _ _ hV.isTrivialisedBy.mem_num)).1 hd
  rwa [dotProduct_smul, hV.isTrivialisedBy.dot_eq_one, smul_eq_mul, mul_one] at this

/-- The arrow `q` kills the generator. -/
theorem map_capArrow_genSection :
    (capComponentSheaf hn d w i).obj.map h.capArrow h.genSection = 0 := by
  refine Subquotient.map_eq_zero_of_smul_mem (capComponentData hn d w i) _ (fun v hv => ?_) _
  refine (h.mem_den_capComponentData_iff hn d w i (Submodule.smul_mem _ _ hv)).2 ?_
  rw [dotProduct_smul, smul_eq_mul]
  refine Ideal.mul_mem_right _ _ ((h.isCrossingIdeals hn d w i).mem_cap_iff.2 ⟨1, ?_⟩)
  rw [one_mul]
  exact (sub_self (capFactor hn d w U c' e)).symm ▸ zero_mem _

variable {E : (crossingProduct hn d w).Modules} (f : shiftedDiagonal hn d w ⟶ E)
  (g : E ⟶ capComponentSheaf hn d w i)

/-- The function `x` is the value of an extension on the open: `q` times a lift of the generator. -/
def IsValue (x : (crossingProduct hn d w).ring U) : Prop :=
  ∃ (y : E.obj.obj (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site))
    (hx : x ∈ (crossingProduct hn d w).piece U (-d - -d)),
    g.hom.app _ y = h.genSection ∧
      E.obj.map h.capArrow y = f.hom.app _ (shiftedSection hn d w ⟨U, -d⟩ x hx)

variable {f g} {hfg : f ≫ g = 0}

/-- Values exist. -/
theorem exists_isValue (hS : (ShortComplex.mk f g hfg).ShortExact) :
    ∃ x, h.IsValue f g x := by
  have : Epi g := hS.epi_g
  obtain ⟨y, hy⟩ := app_surjective g _ h.genSection
  obtain ⟨m, hm⟩ := exists_of_exact hS.exact _ (E.obj.map h.capArrow y) (by
    show g.hom.app _ (E.obj.map h.capArrow y) = 0
    rw [app_map, hy, h.map_capArrow_genSection])
  obtain ⟨x, hx, rfl⟩ := exists_eq_shiftedSection hn d w m
  exact ⟨x, y, hx, hy, hm.symm⟩

/-- A value restricts to one. -/
theorem IsValue.res {x : (crossingProduct hn d w).ring U} (hv : h.IsValue f g x)
    {V : ChartSet (n + 2) × ChartSet (n + 2)} (hUV : U ≤ V) :
    (h.res hn d w i hUV).IsValue f g ((crossingProduct hn d w).res hUV x) := by
  obtain ⟨y, hx, hy, hq⟩ := hv
  have hV := h.res hn d w i hUV
  let ρ : ∀ k : ℤ, (⟨U, k⟩ : (crossingProduct hn d w).Site) ⟶ ⟨V, k⟩ := fun k =>
    Site.homMk (A := (⟨V, k⟩ : (crossingProduct hn d w).Site)) hUV (a := 1)
      (by rw [sub_self]; exact one_mem_piece V)
  refine ⟨E.obj.map (ρ _) y, res_mem_piece hUV hx, ?_, ?_⟩
  · rw [app_map, hy]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show act (ρ _) (crossingGen hn d w U c e') = _
    exact (act_of_le (ρ _) hUV _).trans ((one_smul _ _).trans (res_crossingGen hn d w hUV c e'))
  · have e₁ : ρ (-η + η') ≫ hV.capArrow = h.capArrow ≫ ρ (-d) := by
      refine Subtype.ext ?_
      refine (Site.comp_coe_eq (ρ (-η + η')) hV.capArrow le_rfl).trans
        (.trans ?_ (Site.comp_coe_eq h.capArrow (ρ (-d)) hUV).symm)
      show (crossingProduct hn d w).res le_rfl 1 * capFactor hn d w V _ _ =
        (crossingProduct hn d w).res hUV (capFactor hn d w U c' e) * 1
      rw [map_one, one_mul, mul_one, res_capFactor]
    rw [map_comp_elem, e₁, ← map_comp_elem, hq, ← app_map, map_shiftedSection hn d w _ hUV]
    exact congrArg _ ((shiftedSection_eq_iff hn d w _ _).2
      (by rw [show (ρ (-d)).1 = 1 from rfl, one_mul, sub_self]; exact zero_mem _))

/-- **Values in two bases agree on the intersection of the two components.** -/
theorem IsValue.sub_mem_capDiagonalIdeal (hS : (ShortComplex.mk f g hfg).ShortExact)
    {c₁ e₁ : Fin 2 × Fin N → chartOverlap hn U.1} {c₁' e₁' : Fin 2 × Fin N → chartOverlap hn U.2}
    {η₁ η₁' : ℤ} {h₁ : IsCrossingBasis hn d w i U c₁ e₁ c₁' e₁' η₁ η₁'}
    {x x₁ : (crossingProduct hn d w).ring U} (hv : h.IsValue f g x)
    (hv₁ : h₁.IsValue f g x₁) : x₁ - x ∈ capDiagonalIdeal hn d w i U := by
  obtain ⟨y, hx, hy, hq⟩ := hv
  obtain ⟨y₁, hx₁, hy₁, hq₁⟩ := hv₁
  have : Mono f := hS.mono_f
  let r : (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) ⟶ ⟨U, -η₁ + η₁'⟩ :=
    Site.homMk le_rfl (a := crossingGen hn d w U e c' ⬝ᵥ crossingGen hn d w U c₁ e₁')
      (h.isTrivialisedBy.dot_mem_piece h₁.isTrivialisedBy.isHomogeneous)
  have hr : (capComponentSheaf hn d w i).obj.map r h.genSection = h₁.genSection :=
    h.map_genSection ⟨crossingGen hn d w U c₁ e₁', h₁.isTrivialisedBy.mem_num,
      h₁.isTrivialisedBy.isHomogeneous⟩
  -- `r ≫ q₁` and `q` differ by a function on the crossing
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = r ≫ h₁.capArrow - h.capArrow := ⟨_, rfl⟩
  have hδ : δ.1 ∈ crossingIdeal hn d w i U := by
    have h0 := h.dot_capFactor_sub_mem hn d w i h₁
    rw [dotProduct_smul, smul_eq_mul, mul_comm] at h0
    rw [hδdef]
    show (r ≫ h₁.capArrow).1 - h.capArrow.1 ∈ _
    exact (comp_coe_same hn d w r h₁.capArrow).symm ▸ h0
  let D : (crossingProduct hn d w).Site := ⟨U, -d + (η - d - η')⟩
  have hpiece := h.capFactor_mem_piece
  rw [← add_sub_cancel_left (-d) (η - d - η')] at hpiece
  let u : (⟨U, -d⟩ : (crossingProduct hn d w).Site) ⟶ D := Site.homMk le_rfl hpiece
  obtain ⟨δ', hδ'⟩ := exists_hom_coe_eq hn d w (l := -d) (B := D) le_rfl (a := δ.1) (by
    have := δ.2.1
    rwa [show D.wt - -d = -d - (-η + η') by show -d + (η - d - η') - -d = _; ring])
  have hzero : E.obj.map δ y = 0 := by
    refine map_eq_zero_of_comp hS (u := u) (s := h.capArrow) (r' := δ') (Subtype.ext ?_)
      (h.injective_map_capFactor hn d w i (-d) _) ?_ hq
      (map_eq_zero_of_mem_diagonalIdeal hn d w δ' le_rfl
        (hδ'.symm ▸ crossingIdeal_le_diagonalIdeal hn d w i U hδ) _)
    · exact (comp_coe_same hn d w δ u).trans ((mul_comm δ.1 u.1).trans
        ((congrArg (fun z => u.1 * z) hδ'.symm).trans (comp_coe_same hn d w h.capArrow δ').symm))
    · rw [hy, hδdef, Functor.map_sub]
      show (capComponentSheaf hn d w i).obj.map (r ≫ h₁.capArrow) h.genSection -
        (capComponentSheaf hn d w i).obj.map h.capArrow h.genSection = 0
      rw [← map_comp_elem, hr, h₁.map_capArrow_genSection, h.map_capArrow_genSection, sub_zero]
  obtain ⟨m, hm⟩ := exists_of_exact hS.exact _ (y₁ - E.obj.map r y) (by
    show g.hom.app _ (y₁ - E.obj.map r y) = 0
    rw [map_sub, app_map, hy, hy₁, hr, sub_self])
  obtain ⟨a, ha, rfl⟩ := exists_eq_shiftedSection hn d w m
  replace hm := congrArg (E.obj.map h₁.capArrow) hm
  rw [map_sub, hq₁, map_comp_elem] at hm
  have hz : E.obj.map (r ≫ h₁.capArrow) y = E.obj.map h.capArrow y := by
    rw [← sub_eq_zero]
    rw [hδdef, Functor.map_sub] at hzero
    exact hzero
  rw [hz, hq] at hm
  have hm' := app_injective f _ ((app_map f h₁.capArrow _).trans (hm.trans
    ((map_sub (f.hom.app _).hom _ _).symm)))
  have h1 := (Submodule.Quotient.eq _).1
    ((map_shiftedSection hn d w h₁.capArrow (le_refl U) ha).symm.trans hm')
  have h2 : h₁.capArrow.1 * (crossingProduct hn d w).res le_rfl a - (x₁ - x) ∈
      diagonalIdeal hn d w U :=
    (mem_den_diagonalData_iff hn d w _).1 h1
  have hcap : capFactor hn d w U c₁' e₁ ∈ capComponentIdeal hn d w i U :=
    (h₁.isCrossingIdeals hn d w i).mem_cap_iff.2
      ⟨1, by rw [one_mul]; exact (sub_self (capFactor hn d w U c₁' e₁)).symm ▸ zero_mem _⟩
  have h3 := sub_mem (capComponentIdeal_le hn d w i U (Ideal.mul_mem_right
    ((crossingProduct hn d w).res le_rfl a) _ hcap)) (diagonalIdeal_le hn d w i U h2)
  rwa [show capFactor hn d w U c₁' e₁ = h₁.capArrow.1 from rfl, sub_sub_cancel] at h3

/-- A function of weight `j` vanishing on the intersection of the two components is a homogeneous
multiple of `q` on the diagonal. -/
theorem exists_factor_of_mem_capDiagonalIdeal {j : ℤ} {x : (crossingProduct hn d w).ring U}
    (hj : x ∈ (crossingProduct hn d w).piece U j) (hx : x ∈ capDiagonalIdeal hn d w i U) :
    ∃ a ∈ (crossingProduct hn d w).piece U (j - (η - d - η')),
      x - a * capFactor hn d w U c' e ∈ diagonalIdeal hn d w U := by
  obtain ⟨t, ht, v, hv, htv⟩ := Submodule.mem_sup.1 (capDiagonalIdeal_le hn d w i U hx)
  obtain ⟨a, ha⟩ := (h.isCrossingIdeals hn d w i).mem_cap_iff.1 hv
  have hxa : x - a * capFactor hn d w U c' e ∈ diagonalIdeal hn d w U := by
    rw [show x - a * capFactor hn d w U c' e = t + v - a * capFactor hn d w U c' e from
      congrArg (fun z => z - a * capFactor hn d w U c' e) htv.symm, add_sub_assoc]
    exact add_mem ht (crossingIdeal_le_diagonalIdeal hn d w i U ha)
  exact exists_homogeneous_factor (X := crossingProduct hn d w)
    (fun x hx j => component_mem_locusIdeal d w (Rel := fun _ _ M M' => M = M')
      (fun _ _ _ _ f _ _ h => congrArg (Chain.map f) h)
      (fun _ _ _ _ hu _ _ h => congrArg (fun M : Chain _ N (n + 2) => M.scale hu) h) hx j)
    h.capFactor_mem_piece hj hxa

/-- An arrow killing the generator is `q` times one up to a function vanishing on the diagonal. -/
theorem exists_sub_comp_capArrow_mem {B : (crossingProduct hn d w).Site} (hUV : U ≤ B.pos)
    (r : (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) ⟶ B)
    (hr : (capComponentSheaf hn d w i).obj.map r h.genSection = 0) :
    ∃ q : (⟨U, -d⟩ : (crossingProduct hn d w).Site) ⟶ B,
      (r - h.capArrow ≫ q).1 ∈ diagonalIdeal hn d w B.pos := by
  obtain ⟨b, hb⟩ := ((h.res hn d w i hUV).isCrossingIdeals hn d w i).mem_cap_iff.1
    (h.mem_capComponentIdeal_of_map_genSection r hUV hr)
  obtain ⟨b', hb', hrb⟩ := exists_homogeneous_factor (X := crossingProduct hn d w)
    (fun x hx j => component_mem_crossingIdeal hn d w i hx j)
    (h.res hn d w i hUV).capFactor_mem_piece r.2.1 hb
  rw [show B.wt - (-η + η') - (η - d - η') = B.wt - -d by ring] at hb'
  refine ⟨Site.homMk hUV hb', crossingIdeal_le_diagonalIdeal hn d w i B.pos ?_⟩
  show r.1 - (h.capArrow ≫ Site.homMk hUV hb').1 ∈ _
  rw [Site.comp_coe_eq h.capArrow (Site.homMk hUV hb') hUV]
  show r.1 - (crossingProduct hn d w).res hUV (capFactor hn d w U c' e) * b' ∈ _
  rw [res_capFactor, mul_comm]
  exact hrb

/-- On an open the arrows killing the generator are multiples of `q` up to arrows killing the
diagonal. -/
theorem exists_multiple_capArrow (B : (crossingProduct hn d w).Site)
    (r : (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) ⟶ B)
    (hr : (capComponentSheaf hn d w i).obj.map r h.genSection = 0) :
    ∃ (q : (⟨U, -d⟩ : (crossingProduct hn d w).Site) ⟶ B) (D : (crossingProduct hn d w).Site)
      (t : B ⟶ D) (r' : (⟨U, -d⟩ : (crossingProduct hn d w).Site) ⟶ D),
      (r - h.capArrow ≫ q) ≫ t = h.capArrow ≫ r' ∧
        Function.Injective ((shiftedDiagonal hn d w).obj.map t) ∧
          ∀ m, (shiftedDiagonal hn d w).obj.map r' m = 0 := by
  by_cases hUV : U ≤ B.pos
  · obtain ⟨q, hq⟩ := h.exists_sub_comp_capArrow_mem hUV r hr
    generalize hδ : r - h.capArrow ≫ q = δ at hq
    obtain ⟨V, l⟩ := B
    have hpiece := (h.res hn d w i hUV).capFactor_mem_piece
    rw [← add_sub_cancel_left l (η - d - η')] at hpiece
    have hδ' : δ.1 ∈ (crossingProduct hn d w).piece V (l + (η - d - η') - -d) := by
      have := δ.2.1
      rwa [show l + (η - d - η') - -d = l - (-η + η') by ring]
    let u : (⟨V, l⟩ : (crossingProduct hn d w).Site) ⟶ ⟨V, l + (η - d - η')⟩ :=
      Site.homMk le_rfl hpiece
    obtain ⟨r', hr'⟩ := exists_hom_coe_eq hn d w (B := ⟨V, l + (η - d - η')⟩) hUV hδ'
    refine ⟨q, ⟨V, l + (η - d - η')⟩, u, r', ?_,
      (h.res hn d w i hUV).injective_map_capFactor hn d w i (-d) _,
      map_eq_zero_of_mem_diagonalIdeal hn d w r' hUV (hr'.symm ▸ hq)⟩
    rw [hδ]
    refine comp_eq_comp hn d w δ u h.capArrow r' (le_refl V) hUV ?_
    exact (congrArg (fun z => z * u.1) ((crossingProduct hn d w).res_self V δ.1)).trans
      ((mul_comm δ.1 u.1).trans
        ((congrArg (fun z => z * δ.1) (res_capFactor hn d w hUV c' e).symm).trans
          (congrArg (fun z => (crossingProduct hn d w).res hUV (capFactor hn d w U c' e) * z)
            hr'.symm)))
  · obtain rfl : r = 0 := Subtype.ext (r.2.2 hUV)
    exact ⟨0, B, 𝟙 B, 0, by simp, by rw [CategoryTheory.Functor.map_id]; exact fun _ _ h => h,
      fun m => by rw [CategoryTheory.Functor.map_zero]; rfl⟩

variable {k : ℂ}

/-- **The images on an open of value `k` modulo `q`.** -/
theorem IsValue.exists_isExtensionImage (hS : (ShortComplex.mk f g hfg).ShortExact)
    {x : (crossingProduct hn d w).ring U} (hv : h.IsValue f g x)
    (hk : x - k • 1 ∈ capDiagonalIdeal hn d w i U) {l : ℤ}
    (z : (twistedCrossingSheaf d w hn i).obj.obj (⟨U, l⟩ : (crossingProduct hn d w).Site)) :
    ∃ z', IsExtensionImage (sectionLinearHom hn d w i).toHomTwist
      (twistedToCapComponent hn d w i).toHom f g k z z' := by
  obtain ⟨y, hx, hy, hq⟩ := hv
  obtain ⟨a, ha, hxa⟩ := h.exists_factor_of_mem_capDiagonalIdeal (j := -d - -d)
    (Submodule.sub_mem _ hx (Submodule.smul_mem _ k (by rw [sub_self]; exact one_mem_piece U))) hk
  rw [show -d - -d - (η - d - η') = -η + η' - -d by ring] at ha
  let gen : (twistedCrossingData hn d w i).weightPart
      (⟨U, -η + η'⟩ : (crossingProduct hn d w).Site) :=
    ⟨crossingGen hn d w U c e', h.isTrivialisedBy.mem_num, h.isTrivialisedBy.isHomogeneous⟩
  refine GradedRingDiagram.exists_isExtensionImage (shortExact_twistedCrossingSheaf hn d w i) hS
    h.capArrow (e := Submodule.Quotient.mk gen) (e' := y)
    (c₀ := shiftedSection hn d w ⟨U, -d⟩ 1 (by rw [sub_self]; exact one_mem_piece U))
    (a := shiftedSection hn d w ⟨U, -η + η'⟩ a ha)
    hy ?_ ?_ (fun z => ?_) (fun B r hr => h.exists_multiple_capArrow B r hr) z
  · refine (Submodule.Quotient.eq _).2 ?_
    show act h.capArrow gen.1 - (1 : (crossingProduct hn d w).ring U) • capSection hn d w i U ∈
      (twistedCrossingData hn d w i).den U
    rw [show act h.capArrow gen.1 = capFactor hn d w U c' e • crossingGen hn d w U c e' from
      act_homMk _ _, one_smul]
    have hcap : capSection hn d w i U ∈ (twistData hn d w i).num U :=
      Submodule.smul_mem _ _ (basisAt hn d w i U).2.isTrivialisedBy.mem_num
    refine (h.mem_den_twistedCrossingData_iff hn d w i
      (_root_.sub_mem (Submodule.smul_mem _ _ h.isTrivialisedBy.mem_num) hcap)).2 ?_
    rw [dotProduct_sub, dotProduct_smul, h.isTrivialisedBy.dot_eq_one, smul_eq_mul, mul_one,
      ← neg_sub]
    exact neg_mem (dot_capSection_sub_mem hn d w i h)
  · refine hq.trans (congrArg _ (Eq.trans ?_
      (congrArg (fun s => k • shiftedSection hn d w (⟨U, -d⟩ : (crossingProduct hn d w).Site) 1
        (by rw [sub_self]; exact one_mem_piece U) + s)
        (map_shiftedSection hn d w h.capArrow (le_refl U) ha).symm)))
    refine (Submodule.Quotient.eq _).2 ((mem_den_diagonalData_iff hn d w _).2 ?_)
    show x - (k • 1 + capFactor hn d w U c' e * (crossingProduct hn d w).res (le_refl U) a) ∈ _
    rw [(crossingProduct hn d w).res_self, ← sub_sub, mul_comm]
    exact hxa
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨_, h.map_genSection v⟩

end IsCrossingBasis

/-- Values on the opens in bases there form a compatible family on the intersection of the
components. -/
theorem isCompatibleFamily_value {E : (crossingProduct hn d w).Modules}
    {f : shiftedDiagonal hn d w ⟶ E} {g : E ⟶ capComponentSheaf hn d w i} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    {c e : ∀ U : ChartSet (n + 2) × ChartSet (n + 2), Fin 2 × Fin N → chartOverlap hn U.1}
    {c' e' : ∀ U : ChartSet (n + 2) × ChartSet (n + 2), Fin 2 × Fin N → chartOverlap hn U.2}
    {η η' : ChartSet (n + 2) × ChartSet (n + 2) → ℤ}
    (h : ∀ U, IsCrossingBasis hn d w i U (c U) (e U) (c' U) (e' U) (η U) (η' U))
    {x : ∀ U, (crossingProduct hn d w).ring U} (hx : ∀ U, (h U).IsValue f g (x U)) :
    IsCompatibleFamily hn hn
      (fun A _ K L => K = L ∧ L.member (i + 2) = (L.member i).comap (shift A N)) x := by
  intro U V hUV
  have h1 : (crossingProduct hn d w).res hUV (x U) - x V ∈ capDiagonalIdeal hn d w i V :=
    (hx V).sub_mem_capDiagonalIdeal _ hS ((hx U).res _ hUV)
  exact h1

/-- **A nonsplit extension of `Q` by the twist of `O_Δ` is `O_Z ⊗ E^∨ ⊗ E'`.** -/
theorem nonempty_iso_twistedCrossingSheaf {E : (crossingProduct hn d w).Modules}
    {f : shiftedDiagonal hn d w ⟶ E} {g : E ⟶ capComponentSheaf hn d w i} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hns : IsEmpty (ShortComplex.mk f g hfg).Splitting) :
    Nonempty (twistedCrossingSheaf d w hn i ≅ E) := by
  refine nonempty_iso_of_extensionImage (shortExact_twistedCrossingSheaf hn d w i) hS
    (exists_kill_capComponent hn d w i (-d)) hns ?_
  choose c e c' e' η η' h using exists_isCrossingBasis hn d w i
  choose x hx using fun U => (h U).exists_isValue hS
  obtain ⟨k, hk⟩ := exists_sub_algebraMap_mem_capDiagonal (Nat.le_of_lt_succ i.2)
    (isCompatibleFamily_value hn d w i hS h hx)
  refine ⟨k, fun A z => ?_⟩
  exact (hx A.pos).exists_isExtensionImage _ hS (hk A.pos) z

/-- **In the derived category the middles of two triangles from the twist of `O_Δ` to `Q` that are
not the sums of the ends are isomorphic.** -/
theorem nonempty_iso_of_nonsplit_crossing
    {E E' : DerivedCategory (crossingProduct hn d w).Modules}
    {f : (DerivedCategory.singleFunctor _ 0).obj (shiftedDiagonal hn d w) ⟶ E}
    {g : E ⟶ (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i)}
    {δ : (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj (shiftedDiagonal hn d w))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _)
    {f' : (DerivedCategory.singleFunctor _ 0).obj (shiftedDiagonal hn d w) ⟶ E'}
    {g' : E' ⟶ (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i)}
    {δ' : (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj (shiftedDiagonal hn d w))⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk f' g' δ' ∈ distTriang _)
    (hE : IsEmpty (E ≅ (DerivedCategory.singleFunctor _ 0).obj (shiftedDiagonal hn d w) ⊞
      (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i)))
    (hE' : IsEmpty (E' ≅ (DerivedCategory.singleFunctor _ 0).obj (shiftedDiagonal hn d w) ⊞
      (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i))) :
    Nonempty (E ≅ E') := by
  refine DerivedCategory.nonempty_iso_of_nonsplit (fun S S' hS hS' e₁ e₃ e₁' e₃' hns hns' => ?_)
    hT hT' hE hE'
  have key : ∀ S : ShortComplex (crossingProduct hn d w).Modules, S.ShortExact →
      (S.X₁ ≅ shiftedDiagonal hn d w) → (S.X₃ ≅ capComponentSheaf hn d w i) →
        IsEmpty S.Splitting → Nonempty (twistedCrossingSheaf d w hn i ≅ S.X₂) := by
    intro S hS e₁ e₃ hns
    let e : ShortComplex.mk (e₁.inv ≫ S.f) (S.g ≫ e₃.hom) (by simp) ≅ S :=
      ShortComplex.isoMk e₁.symm (Iso.refl _) e₃.symm (by simp) (by simp)
    exact nonempty_iso_twistedCrossingSheaf hn d w i (ShortComplex.shortExact_of_iso e.symm hS)
      ⟨fun s => hns.elim (s.ofIso e)⟩
  obtain ⟨a⟩ := key S hS e₁ e₃ hns
  obtain ⟨b⟩ := key S' hS' e₁' e₃' hns'
  exact ⟨a.symm ≪≫ b⟩

end CautisKamnitzer

end
