import Canon.AlgebraicTopology.ComplexOriented.MoravaETheory
import Canon.AlgebraicTopology.ComplexOriented.MoravaETheory.Sanity

noncomputable section

open CategoryTheory MvPowerSeries

namespace HT.Witnesses.AlgebraicTopology.ComplexOriented.MoravaETheory

section Relations

variable {A B : Type} [CommRing A] [CommRing B]

/-- The series `P(P(x, y), z)`. -/
def assocL (P : MvPowerSeries (Fin 2) A) : MvPowerSeries (Fin 3) A :=
  P.subst ![P.subst ![(X 0 : MvPowerSeries (Fin 3) A), X 1], X 2]

/-- The series `P(x, P(y, z))`. -/
def assocR (P : MvPowerSeries (Fin 2) A) : MvPowerSeries (Fin 3) A :=
  P.subst ![(X 0 : MvPowerSeries (Fin 3) A), P.subst ![X 1, X 2]]

/-- The series `P(y, x)`. -/
def swap (P : MvPowerSeries (Fin 2) A) : MvPowerSeries (Fin 2) A :=
  P.subst ![(X 1 : MvPowerSeries (Fin 2) A), X 0]

/-- Index of the defining relations of a commutative formal group law. -/
abbrev FGLRel : Type := Unit ⊕ Unit ⊕ (Fin 3 →₀ ℕ) ⊕ (Fin 2 →₀ ℕ)

/-- The defining relations of a commutative formal group law, as elements of `A`: the linear
coefficients minus `1`, the coefficients of `P(P(x,y),z) - P(x,P(y,z))` and of
`P(x,y) - P(y,x)`. -/
def fglRel (P : MvPowerSeries (Fin 2) A) : FGLRel → A
  | .inl _ => coeff (Finsupp.single 0 1) P - 1
  | .inr (.inl _) => coeff (Finsupp.single 1 1) P - 1
  | .inr (.inr (.inl e)) => coeff e (assocL P) - coeff e (assocR P)
  | .inr (.inr (.inr e)) => coeff e P - coeff e (swap P)

theorem vec_map {τ : Type} (f : A →+* B) (a b : MvPowerSeries τ A) :
    (fun i ↦ (![a, b] i).map f) = ![a.map f, b.map f] := by
  ext1 i; fin_cases i <;> rfl

theorem fglRel_map (f : A →+* B) (P : MvPowerSeries (Fin 2) A) (hP : constantCoeff P = 0)
    (i : FGLRel) : f (fglRel P i) = fglRel (P.map f) i := by
  rcases i with _ | _ | e | e
  · simp [fglRel]
  · simp [fglRel]
  · simp only [fglRel, map_sub, ← coeff_map, assocL, assocR]
    rw [map_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hP),
      map_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hP), vec_map, vec_map,
      map_subst HasSubst.X_X, map_subst HasSubst.X_X, vec_map, vec_map]
    simp only [map_X]
  · simp only [fglRel, map_sub, ← coeff_map, swap]
    rw [map_subst HasSubst.X_X, vec_map]
    simp only [map_X]

theorem fglRel_eq_zero (G : FormalGroup A) [G.IsComm] (i : FGLRel) :
    fglRel G.toPowerSeries i = 0 := by
  rcases i with _ | _ | e | e
  · simp [fglRel, G.lin_coeff_X]
  · simp [fglRel, G.lin_coeff_Y]
  · simp only [fglRel, assocL, assocR, sub_eq_zero]
    exact congrArg (coeff e) G.assoc
  · simp only [fglRel, swap, sub_eq_zero]
    exact congrArg (coeff e) (FormalGroup.IsComm.comm (F := G))

/-- A commutative formal group law from a series satisfying the relations. -/
def mkFGL (P : MvPowerSeries (Fin 2) A) (hP : constantCoeff P = 0)
    (h : ∀ i, fglRel P i = 0) : FormalGroup.FGL A where
  toFormalGroup :=
    { toPowerSeries := P
      zero_constantCoeff := hP
      lin_coeff_X := sub_eq_zero.mp (h (.inl ()))
      lin_coeff_Y := sub_eq_zero.mp (h (.inr (.inl ())))
      assoc := by
        ext e
        exact sub_eq_zero.mp (h (.inr (.inr (.inl e)))) }
  isComm := ⟨by ext e; exact sub_eq_zero.mp (h (.inr (.inr (.inr e))))⟩

/-- The exponents `e ≠ 0`: they index the generators `a_e` of the Lazard ring. -/
abbrev Exp : Type := {e : Fin 2 →₀ ℕ // e ≠ 0}

/-- The series `∑_{e ≠ 0} a_e x^e` with prescribed coefficients `a`. -/
def genLaw (a : Exp → A) : MvPowerSeries (Fin 2) A :=
  fun e ↦ if h : e = 0 then 0 else a ⟨e, h⟩

theorem constantCoeff_genLaw (a : Exp → A) : constantCoeff (genLaw a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [genLaw, coeff_apply]

theorem map_genLaw (f : A →+* B) (a : Exp → A) : (genLaw a).map f = genLaw (f ∘ a) := by
  ext e; rw [coeff_map]; simp only [genLaw, coeff_apply]; split_ifs <;> simp

theorem coeff_genLaw (a : Exp → A) (e : Exp) : coeff e.1 (genLaw a) = a e := by
  simp [genLaw, coeff_apply, e.2]

theorem genLaw_coeff (P : MvPowerSeries (Fin 2) A) (hP : constantCoeff P = 0) :
    genLaw (fun e ↦ coeff e.1 P) = P := by
  ext e
  by_cases h : e = 0
  · subst h; rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hP,
      constantCoeff_genLaw]
  · exact coeff_genLaw _ ⟨e, h⟩

/-- Index of the defining relations of an isomorphism of formal group laws. -/
abbrev IsoRel : Type := ℕ ⊕ ℕ ⊕ (Fin 2 →₀ ℕ) ⊕ (Fin 2 →₀ ℕ)

/-- The defining relations of an isomorphism `h : P → Q` with inverse `i`, as elements of `A`:
the coefficients of `i(h(x)) - x`, `h(i(x)) - x`, `h(P(x, y)) - Q(h(x), h(y))` and
`i(Q(x, y)) - P(i(x), i(y))`. -/
def isoRel (P Q : MvPowerSeries (Fin 2) A) (h i : PowerSeries A) : IsoRel → A
  | .inl n => PowerSeries.coeff n (i.subst h) - PowerSeries.coeff n PowerSeries.X
  | .inr (.inl n) => PowerSeries.coeff n (h.subst i) - PowerSeries.coeff n PowerSeries.X
  | .inr (.inr (.inl e)) => coeff e (h.subst P) -
      coeff e (Q.subst fun j ↦ h.subst (X j : MvPowerSeries (Fin 2) A))
  | .inr (.inr (.inr e)) => coeff e (i.subst Q) -
      coeff e (P.subst fun j ↦ i.subst (X j : MvPowerSeries (Fin 2) A))

theorem map_powerSeries_subst {τ : Type} (f : A →+* B) (p : PowerSeries A)
    (a : MvPowerSeries τ A) (ha : constantCoeff a = 0) :
    (p.subst a).map f = (PowerSeries.map f p).subst (a.map f) :=
  PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha) p

theorem map_subst_comp (f : A →+* B) (Q : MvPowerSeries (Fin 2) A) (h : PowerSeries A)
    (hh : PowerSeries.constantCoeff h = 0) :
    (Q.subst fun j ↦ h.subst (X j : MvPowerSeries (Fin 2) A)).map f =
      (Q.map f).subst fun j ↦ (PowerSeries.map f h).subst (X j : MvPowerSeries (Fin 2) B) := by
  rw [MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero fun j ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X j) h hh)]
  congr 1
  funext j
  rw [map_powerSeries_subst f h _ (constantCoeff_X j), map_X]

theorem isoRel_map (f : A →+* B) (P Q : MvPowerSeries (Fin 2) A) (h i : PowerSeries A)
    (hP : constantCoeff P = 0) (hQ : constantCoeff Q = 0)
    (hh : PowerSeries.constantCoeff h = 0) (hi : PowerSeries.constantCoeff i = 0) (n : IsoRel) :
    f (isoRel P Q h i n) =
      isoRel (P.map f) (Q.map f) (PowerSeries.map f h) (PowerSeries.map f i) n := by
  rcases n with n | n | e | e
  · simp only [isoRel, map_sub, ← PowerSeries.coeff_map, PowerSeries.map_X]
    exact congrArg (PowerSeries.coeff n · - PowerSeries.coeff n PowerSeries.X)
      (map_powerSeries_subst f i h hh)
  · simp only [isoRel, map_sub, ← PowerSeries.coeff_map, PowerSeries.map_X]
    exact congrArg (PowerSeries.coeff n · - PowerSeries.coeff n PowerSeries.X)
      (map_powerSeries_subst f h i hi)
  · simp only [isoRel, map_sub, ← coeff_map]
    rw [map_powerSeries_subst f h P hP, map_subst_comp f Q h hh]
  · simp only [isoRel, map_sub, ← coeff_map]
    rw [map_powerSeries_subst f i Q hQ, map_subst_comp f P i hi]

theorem isoRel_eq_zero {F G : FormalGroup A} (g : FormalGroup.Iso F G) (n : IsoRel) :
    isoRel F.toPowerSeries G.toPowerSeries g.hom g.inv n = 0 := by
  rcases n with n | n | e | e <;> simp only [isoRel, sub_eq_zero]
  · rw [g.inv_subst_hom]
  · rw [g.hom_subst_inv]
  · rw [g.map_hom]
  · rw [g.map_inv]

/-- The series `∑_{n ≥ 0} b_n x^{n+1}` with prescribed coefficients `b`. -/
def genIso (b : ℕ → A) : PowerSeries A := PowerSeries.X * PowerSeries.mk b

theorem constantCoeff_genIso (b : ℕ → A) : PowerSeries.constantCoeff (genIso b) = 0 := by
  simp [genIso]

theorem map_genIso (f : A →+* B) (b : ℕ → A) : PowerSeries.map f (genIso b) = genIso (f ∘ b) := by
  ext n; rcases n with _ | n <;> simp [genIso, PowerSeries.coeff_succ_X_mul]

theorem coeff_genIso (b : ℕ → A) (n : ℕ) : PowerSeries.coeff (n + 1) (genIso b) = b n := by
  simp [genIso, PowerSeries.coeff_succ_X_mul]

theorem genIso_coeff (h : PowerSeries A) (hh : PowerSeries.constantCoeff h = 0) :
    genIso (fun n ↦ PowerSeries.coeff (n + 1) h) = h := by
  ext n; rcases n with _ | n
  · simp [genIso, hh]
  · exact coeff_genIso _ n

end Relations

section Lazard

open MvPolynomial (X)

/-- The Lazard ideal: the relations of a commutative formal group law among the coefficients
`a_e` of the generic series `∑_{e ≠ 0} a_e x^e` over `ℤ[a_e]`. -/
def lazardIdeal : Ideal (MvPolynomial Exp ℤ) :=
  Ideal.span (Set.range (fglRel (genLaw (MvPolynomial.X (R := ℤ)))))

/-- The Lazard ring `L = ℤ[a_e : e ≠ 0] ⧸ (relations of a commutative formal group law)`. -/
abbrev Lazard : Type := MvPolynomial Exp ℤ ⧸ lazardIdeal

/-- Generic relations vanish after a ring map `f` whenever they vanish at the images. -/
theorem fglRel_genLaw_comp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : Exp → A)
    (i : FGLRel) : f (fglRel (genLaw a) i) = fglRel (genLaw (f ∘ a)) i := by
  rw [fglRel_map f _ (constantCoeff_genLaw a), map_genLaw]

/-- The universal formal group law over the Lazard ring. -/
def lazardFGL : FormalGroup.FGL Lazard :=
  mkFGL (genLaw (Ideal.Quotient.mk lazardIdeal ∘ MvPolynomial.X)) (constantCoeff_genLaw _)
    fun i ↦ by
      rw [← fglRel_genLaw_comp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- The map `ℤ[a_e] → A` sending `a_e` to the coefficient of `x^e` in `G`. -/
def lazardEval {A : Type} [CommRing A] (G : FormalGroup.FGL A) : MvPolynomial Exp ℤ →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) fun e ↦ coeff e.1 G.toFormalGroup.toPowerSeries

theorem lazardIdeal_le_ker {A : Type} [CommRing A] (G : FormalGroup.FGL A) :
    lazardIdeal ≤ RingHom.ker (lazardEval G) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, fglRel_genLaw_comp]
  have : (lazardEval G ∘ MvPolynomial.X) = fun e : Exp ↦ coeff e.1 G.toFormalGroup.toPowerSeries :=
    funext fun e ↦ MvPolynomial.eval₂Hom_X' _ _ _
  rw [this, genLaw_coeff _ G.toFormalGroup.zero_constantCoeff]
  exact fglRel_eq_zero _ i

/-- The classifying map `L → A` of a commutative formal group law `G` over `A`. -/
def lazardLift {A : Type} [CommRing A] (G : FormalGroup.FGL A) : Lazard →+* A :=
  Ideal.Quotient.lift lazardIdeal (lazardEval G) fun _ ha ↦ lazardIdeal_le_ker G ha

theorem lazardLift_mk_X {A : Type} [CommRing A] (G : FormalGroup.FGL A) (e : Exp) :
    lazardLift G (Ideal.Quotient.mk lazardIdeal (MvPolynomial.X e)) =
      coeff e.1 G.toFormalGroup.toPowerSeries := by
  simp [lazardLift, lazardEval]

theorem fgl_ext {A : Type} [CommRing A] {F G : FormalGroup.FGL A}
    (h : F.toFormalGroup.toPowerSeries = G.toFormalGroup.toPowerSeries) : F = G := by
  obtain ⟨⟨F, _, _, _, _⟩, _⟩ := F
  obtain ⟨⟨G, _, _, _, _⟩, _⟩ := G
  cases h
  rfl

theorem baseChange_lazardFGL_toPowerSeries {A : Type} [CommRing A] (φ : Lazard →+* A) :
    ((FormalGroup.FGL.baseChange φ).obj lazardFGL).toFormalGroup.toPowerSeries =
      genLaw (fun e ↦ φ (Ideal.Quotient.mk lazardIdeal (MvPolynomial.X e))) :=
  map_genLaw φ _

theorem lazard_isUniversal (A : Type) [CommRing A] (G : FormalGroup.FGL A) :
    ∃! φ : Lazard →+* A, (FormalGroup.FGL.baseChange φ).obj lazardFGL = G := by
  refine ⟨lazardLift G, fgl_ext ?_, fun φ hφ ↦ ?_⟩
  · rw [baseChange_lazardFGL_toPowerSeries]
    simp only [lazardLift_mk_X]
    exact genLaw_coeff _ G.toFormalGroup.zero_constantCoeff
  · refine Ideal.Quotient.ringHom_ext
      (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun e ↦ ?_)
    · have := congrArg (fun F : FormalGroup.FGL A ↦ coeff e.1 F.toFormalGroup.toPowerSeries) hφ
      simp only [baseChange_lazardFGL_toPowerSeries, coeff_genLaw] at this
      rw [RingHom.comp_apply, this, RingHom.comp_apply, lazardLift_mk_X]

/-- `MU_*` as the Lazard ring (Quillen's theorem): the ring `ℤ[a_e : e ≠ 0]` modulo the relations
of a commutative formal group law, with the universal law `∑ a_e x^e`; the classifying map of `G`
sends `a_e` to the coefficient of `x^e` in `G`. -/
def lazardUniversalFGL : FormalGroup.UniversalFGL.{0} where
  L := Lazard
  F := lazardFGL
  isUniversal := lazard_isUniversal

end Lazard

section UniversalIso

/-- Generators of `MU_*MU`: the coefficients `a_e`, `a'_e` of two laws and `b_n`, `c_n` of an
isomorphism `x ↦ ∑ b_n x^{n+1}` between them and of its inverse `x ↦ ∑ c_n x^{n+1}`. -/
abbrev IsoGen : Type := Exp ⊕ Exp ⊕ ℕ ⊕ ℕ

/-- The generic source law `∑ a_e x^e`. -/
def lawL : MvPowerSeries (Fin 2) (MvPolynomial IsoGen ℤ) :=
  genLaw fun e ↦ MvPolynomial.X (.inl e)

/-- The generic target law `∑ a'_e x^e`. -/
def lawR : MvPowerSeries (Fin 2) (MvPolynomial IsoGen ℤ) :=
  genLaw fun e ↦ MvPolynomial.X (.inr (.inl e))

/-- The generic isomorphism `∑ b_n x^{n+1}`. -/
def isoH : PowerSeries (MvPolynomial IsoGen ℤ) :=
  genIso fun n ↦ MvPolynomial.X (.inr (.inr (.inl n)))

/-- The generic inverse `∑ c_n x^{n+1}`. -/
def isoI : PowerSeries (MvPolynomial IsoGen ℤ) :=
  genIso fun n ↦ MvPolynomial.X (.inr (.inr (.inr n)))

/-- The relations: both generic laws are commutative formal group laws and the generic series
is an isomorphism between them with the generic inverse. -/
def isoIdeal : Ideal (MvPolynomial IsoGen ℤ) :=
  Ideal.span (Set.range (fglRel lawL) ∪ Set.range (fglRel lawR) ∪
    Set.range (isoRel lawL lawR isoH isoI))

/-- The ring `MU_*MU ≅ MUP_0 MUP` of the even-periodic encoding: it corepresents isomorphisms of
formal group laws. -/
abbrev IsoRing : Type := MvPolynomial IsoGen ℤ ⧸ isoIdeal

theorem isoIdeal_le_ker {A : Type} [CommRing A] (f : MvPolynomial IsoGen ℤ →+* A)
    (h1 : ∀ i, fglRel (lawL.map f) i = 0) (h2 : ∀ i, fglRel (lawR.map f) i = 0)
    (h3 : ∀ n, isoRel (lawL.map f) (lawR.map f) (PowerSeries.map f isoH)
      (PowerSeries.map f isoI) n = 0) : isoIdeal ≤ RingHom.ker f := by
  refine Ideal.span_le.mpr ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨n, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
  · rw [fglRel_map f lawL (constantCoeff_genLaw _)]; exact h1 i
  · rw [fglRel_map f lawR (constantCoeff_genLaw _)]; exact h2 i
  · rw [isoRel_map f lawL lawR isoH isoI (constantCoeff_genLaw _) (constantCoeff_genLaw _)
      (constantCoeff_genIso _) (constantCoeff_genIso _)]
    exact h3 n

theorem mk_isoIdeal {x : MvPolynomial IsoGen ℤ}
    (hx : x ∈ Set.range (fglRel lawL) ∪ Set.range (fglRel lawR) ∪
      Set.range (isoRel lawL lawR isoH isoI)) : Ideal.Quotient.mk isoIdeal x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hx)

/-- The ring map `L → W` carrying `a_e` to `a_e` (`ι = inl`) or to `a'_e`. -/
def etaAux (ι : Exp → IsoGen) (hι : ∀ i, fglRel (genLaw fun e ↦
    Ideal.Quotient.mk isoIdeal (MvPolynomial.X (ι e))) i = 0) : Lazard →+* IsoRing :=
  Ideal.Quotient.lift lazardIdeal
    ((Ideal.Quotient.mk isoIdeal).comp (MvPolynomial.rename ι).toRingHom) fun a ha ↦ by
      refine (Ideal.span_le.mpr ?_ : lazardIdeal ≤ RingHom.ker _) ha
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, fglRel_genLaw_comp]
      convert hι i using 3
      funext e
      simp

theorem fglRel_lawL_mk (i : FGLRel) :
    fglRel (genLaw fun e ↦ Ideal.Quotient.mk isoIdeal (MvPolynomial.X (.inl e : IsoGen))) i =
      0 := by
  refine (fglRel_genLaw_comp (Ideal.Quotient.mk isoIdeal)
    (fun e ↦ MvPolynomial.X (.inl e : IsoGen)) i).symm.trans ?_
  exact mk_isoIdeal (Or.inl (Or.inl ⟨i, rfl⟩))

theorem fglRel_lawR_mk (i : FGLRel) : fglRel (genLaw fun e ↦
    Ideal.Quotient.mk isoIdeal (MvPolynomial.X (.inr (.inl e) : IsoGen))) i = 0 := by
  refine (fglRel_genLaw_comp (Ideal.Quotient.mk isoIdeal)
    (fun e ↦ MvPolynomial.X (.inr (.inl e) : IsoGen)) i).symm.trans ?_
  exact mk_isoIdeal (Or.inl (Or.inr ⟨i, rfl⟩))

/-- The left unit `η_L : L → W`, `a_e ↦ a_e`. -/
def etaL : Lazard →+* IsoRing := etaAux Sum.inl fglRel_lawL_mk

/-- The right unit `η_R : L → W`, `a_e ↦ a'_e`. -/
def etaR : Lazard →+* IsoRing := etaAux (fun e ↦ .inr (.inl e)) fglRel_lawR_mk

theorem etaL_mk (e : Exp) : etaL (Ideal.Quotient.mk lazardIdeal (MvPolynomial.X e)) =
    Ideal.Quotient.mk isoIdeal (MvPolynomial.X (.inl e)) := by
  simp [etaL, etaAux]

theorem etaR_mk (e : Exp) : etaR (Ideal.Quotient.mk lazardIdeal (MvPolynomial.X e)) =
    Ideal.Quotient.mk isoIdeal (MvPolynomial.X (.inr (.inl e))) := by
  simp [etaR, etaAux]

theorem baseChange_etaL :
    ((FormalGroup.FGL.baseChange etaL).obj lazardFGL).toFormalGroup.toPowerSeries =
      lawL.map (Ideal.Quotient.mk isoIdeal) := by
  rw [baseChange_lazardFGL_toPowerSeries, lawL, map_genLaw]
  simp only [etaL_mk]; rfl

theorem baseChange_etaR :
    ((FormalGroup.FGL.baseChange etaR).obj lazardFGL).toFormalGroup.toPowerSeries =
      lawR.map (Ideal.Quotient.mk isoIdeal) := by
  rw [baseChange_lazardFGL_toPowerSeries, lawR, map_genLaw]
  simp only [etaR_mk]; rfl

theorem isoRel_mk (n : IsoRel) :
    isoRel (lawL.map (Ideal.Quotient.mk isoIdeal)) (lawR.map (Ideal.Quotient.mk isoIdeal))
      (PowerSeries.map (Ideal.Quotient.mk isoIdeal) isoH)
      (PowerSeries.map (Ideal.Quotient.mk isoIdeal) isoI) n = 0 := by
  rw [← isoRel_map _ lawL lawR isoH isoI (constantCoeff_genLaw _) (constantCoeff_genLaw _)
    (constantCoeff_genIso _) (constantCoeff_genIso _)]
  exact mk_isoIdeal (Or.inr ⟨n, rfl⟩)

/-- The universal isomorphism `η_L^* F → η_R^* F`, `x ↦ ∑ b_n x^{n+1}`. -/
def universalIso : (FormalGroup.FGL.baseChange etaL).obj lazardFGL ⟶
    (FormalGroup.FGL.baseChange etaR).obj lazardFGL :=
  have hcc (b : ℕ → MvPolynomial IsoGen ℤ) :
      PowerSeries.constantCoeff (PowerSeries.map (Ideal.Quotient.mk isoIdeal) (genIso b)) = 0 := by
    rw [map_genIso]; exact constantCoeff_genIso _
  FormalGroup.Iso.mk (PowerSeries.map (Ideal.Quotient.mk isoIdeal) isoH)
    (PowerSeries.map (Ideal.Quotient.mk isoIdeal) isoI) (hcc _) (hcc _)
    (by ext n; exact sub_eq_zero.mp (isoRel_mk (.inl n)))
    (by ext n; exact sub_eq_zero.mp (isoRel_mk (.inr (.inl n))))
    (by rw [baseChange_etaL, baseChange_etaR]; ext e
        exact sub_eq_zero.mp (isoRel_mk (.inr (.inr (.inl e)))))
    (by rw [baseChange_etaL, baseChange_etaR]; ext e
        exact sub_eq_zero.mp (isoRel_mk (.inr (.inr (.inr e)))))

section Classify

variable {R : Type} [CommRing R] {G G' : FormalGroup.FGL R} (g : G ⟶ G')

/-- The map `ℤ[a, a', b, c] → R` sending the generators to the coefficients of `G`, `G'`, `g`
and `g⁻¹`. -/
def isoEval : MvPolynomial IsoGen ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun e ↦ coeff e.1 G.toFormalGroup.toPowerSeries)
    (Sum.elim (fun e ↦ coeff e.1 G'.toFormalGroup.toPowerSeries)
      (Sum.elim (fun n ↦ PowerSeries.coeff (n + 1) (FormalGroup.Iso.hom g))
        (fun n ↦ PowerSeries.coeff (n + 1) (FormalGroup.Iso.inv g)))))

theorem lawL_map_isoEval : lawL.map (isoEval g) = G.toFormalGroup.toPowerSeries := by
  rw [lawL, map_genLaw]
  convert genLaw_coeff _ G.toFormalGroup.zero_constantCoeff using 2
  funext e; simp [isoEval]

theorem lawR_map_isoEval : lawR.map (isoEval g) = G'.toFormalGroup.toPowerSeries := by
  rw [lawR, map_genLaw]
  convert genLaw_coeff _ G'.toFormalGroup.zero_constantCoeff using 2
  funext e; simp [isoEval]

theorem isoH_map_isoEval : PowerSeries.map (isoEval g) isoH = FormalGroup.Iso.hom g := by
  rw [isoH, map_genIso]
  convert genIso_coeff _ (FormalGroup.Iso.constantCoeff_hom g) using 2
  funext n; simp [isoEval]

theorem isoI_map_isoEval : PowerSeries.map (isoEval g) isoI = FormalGroup.Iso.inv g := by
  rw [isoI, map_genIso]
  convert genIso_coeff _ (FormalGroup.Iso.constantCoeff_inv g) using 2
  funext n; simp [isoEval]

/-- The map `W → R` classifying `g`. -/
def isoLift : IsoRing →+* R :=
  Ideal.Quotient.lift isoIdeal (isoEval g) fun _ ha ↦ isoIdeal_le_ker (isoEval g)
    (fun i ↦ by rw [lawL_map_isoEval]; exact fglRel_eq_zero _ i)
    (fun i ↦ by rw [lawR_map_isoEval]; exact fglRel_eq_zero _ i)
    (fun n ↦ by
      rw [lawL_map_isoEval, lawR_map_isoEval, isoH_map_isoEval, isoI_map_isoEval]
      exact isoRel_eq_zero g n) ha

end Classify

/-- A ring map out of `W` carrying the universal isomorphism to `g` carries its inverse to `g⁻¹`. -/
theorem map_inv_of_map_hom {R : Type} [CommRing R] {G G' : FormalGroup.FGL R} (g : G ⟶ G')
    (φ : IsoRing →+* R) (h : PowerSeries.map φ (FormalGroup.Iso.hom universalIso) =
      FormalGroup.Iso.hom g) :
    PowerSeries.map φ (FormalGroup.Iso.inv universalIso) = FormalGroup.Iso.inv g := by
  set i' := PowerSeries.map φ (FormalGroup.Iso.inv universalIso)
  have hs {p : PowerSeries R} (hp : PowerSeries.constantCoeff p = 0) : PowerSeries.HasSubst p :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have h1 : PowerSeries.subst (FormalGroup.Iso.hom g) i' = PowerSeries.X := by
    calc PowerSeries.subst (FormalGroup.Iso.hom g) i'
        = PowerSeries.subst (PowerSeries.map φ (FormalGroup.Iso.hom universalIso)) i' := by
          rw [h]
      _ = PowerSeries.map φ (PowerSeries.subst (FormalGroup.Iso.hom universalIso)
          (FormalGroup.Iso.inv universalIso)) :=
          (map_powerSeries_subst φ _ _ (FormalGroup.Iso.constantCoeff_hom universalIso)).symm
      _ = PowerSeries.X := by rw [FormalGroup.Iso.inv_subst_hom]; exact PowerSeries.map_X φ
  calc i' = PowerSeries.subst PowerSeries.X i' := (PowerSeries.X_subst _).symm
    _ = PowerSeries.subst
        (PowerSeries.subst (FormalGroup.Iso.inv g) (FormalGroup.Iso.hom g)) i' := by
        rw [FormalGroup.Iso.hom_subst_inv]
    _ = PowerSeries.subst (FormalGroup.Iso.inv g) (PowerSeries.subst (FormalGroup.Iso.hom g) i') :=
        (PowerSeries.subst_comp_subst_apply (hs (FormalGroup.Iso.constantCoeff_hom g))
          (hs (FormalGroup.Iso.constantCoeff_inv g)) _).symm
    _ = FormalGroup.Iso.inv g := by
        rw [h1, PowerSeries.subst_X (hs (FormalGroup.Iso.constantCoeff_inv g))]

theorem coeff_map_universalIso_hom {R : Type} [CommRing R] (χ : IsoRing →+* R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.map χ (FormalGroup.Iso.hom universalIso)) =
      χ (Ideal.Quotient.mk isoIdeal (MvPolynomial.X (.inr (.inr (.inl n))))) := by
  change PowerSeries.coeff (n + 1) (PowerSeries.map χ
    (PowerSeries.map (Ideal.Quotient.mk isoIdeal) isoH)) = _
  rw [isoH, map_genIso, map_genIso, coeff_genIso]; rfl

theorem coeff_map_universalIso_inv {R : Type} [CommRing R] (χ : IsoRing →+* R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.map χ (FormalGroup.Iso.inv universalIso)) =
      χ (Ideal.Quotient.mk isoIdeal (MvPolynomial.X (.inr (.inr (.inr n))))) := by
  change PowerSeries.coeff (n + 1) (PowerSeries.map χ
    (PowerSeries.map (Ideal.Quotient.mk isoIdeal) isoI)) = _
  rw [isoI, map_genIso, map_genIso, coeff_genIso]; rfl

theorem isoLift_mk {R : Type} [CommRing R] {G G' : FormalGroup.FGL R} (g : G ⟶ G')
    (x : MvPolynomial IsoGen ℤ) : isoLift g (Ideal.Quotient.mk isoIdeal x) = isoEval g x :=
  Ideal.Quotient.lift_mk _ _ _

theorem iso_isUniversal (R : Type) [CommRing R] (G G' : FormalGroup.FGL R) (g : G ⟶ G') :
    ∃! φ : IsoRing →+* R, φ.comp etaL = lazardUniversalFGL.classify G ∧
      φ.comp etaR = lazardUniversalFGL.classify G' ∧
      PowerSeries.map φ (FormalGroup.Iso.hom universalIso) = FormalGroup.Iso.hom g := by
  have hL : (isoLift g).comp etaL = lazardUniversalFGL.classify G := by
    refine (lazardUniversalFGL.isUniversal R G).unique (fgl_ext ?_)
      (lazardUniversalFGL.isUniversal R G).exists.choose_spec
    refine (baseChange_lazardFGL_toPowerSeries ((isoLift g).comp etaL)).trans ?_
    convert genLaw_coeff _ G.toFormalGroup.zero_constantCoeff using 2
    funext e
    rw [RingHom.comp_apply, etaL_mk, isoLift_mk]
    simp [isoEval]
  have hR : (isoLift g).comp etaR = lazardUniversalFGL.classify G' := by
    refine (lazardUniversalFGL.isUniversal R G').unique (fgl_ext ?_)
      (lazardUniversalFGL.isUniversal R G').exists.choose_spec
    refine (baseChange_lazardFGL_toPowerSeries ((isoLift g).comp etaR)).trans ?_
    convert genLaw_coeff _ G'.toFormalGroup.zero_constantCoeff using 2
    funext e
    rw [RingHom.comp_apply, etaR_mk, isoLift_mk]
    simp [isoEval]
  have hH : PowerSeries.map (isoLift g) (FormalGroup.Iso.hom universalIso) =
      FormalGroup.Iso.hom g := by
    ext n
    rcases n with _ | n
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, FormalGroup.Iso.constantCoeff_hom,
        map_zero, FormalGroup.Iso.constantCoeff_hom]
    · rw [coeff_map_universalIso_hom, isoLift_mk]
      simp [isoEval]
  refine ⟨isoLift g, ⟨hL, hR, hH⟩, fun φ ⟨h1, h2, h3⟩ ↦ ?_⟩
  have hI := (map_inv_of_map_hom g φ h3).trans (map_inv_of_map_hom g _ hH).symm
  refine Ideal.Quotient.ringHom_ext
    (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun x ↦ ?_)
  rcases x with e | e | n | n <;> simp only [RingHom.comp_apply]
  · rw [← etaL_mk, ← RingHom.comp_apply φ, ← RingHom.comp_apply (isoLift g), h1, hL]
  · rw [← etaR_mk, ← RingHom.comp_apply φ, ← RingHom.comp_apply (isoLift g), h2, hR]
  · rw [← coeff_map_universalIso_hom, ← coeff_map_universalIso_hom, h3, hH]
  · rw [← coeff_map_universalIso_inv, ← coeff_map_universalIso_inv, hI]

/-- `MU_*MU` (in the even-periodic encoding `MUP_0 MUP`, Rezk Theorem 6.2 with `b_0` inverted):
the ring `ℤ[a_e, a'_e, b_n, c_n]` modulo the relations saying that `∑ a_e x^e` and `∑ a'_e x^e`
are commutative formal group laws and `∑ b_n x^{n+1}` is an isomorphism between them with inverse
`∑ c_n x^{n+1}`; `η_L`, `η_R` send `a_e` to `a_e`, `a'_e`, and the universal isomorphism is
`∑ b_n x^{n+1}`. -/
def lazardUniversalIso : lazardUniversalFGL.UniversalIso where
  W := IsoRing
  ηL := etaL
  ηR := etaR
  iso := universalIso
  isUniversal := iso_isUniversal

end UniversalIso

section Coaction

open ChangeOfRings

local notation "𝐋" => lazardUniversalFGL.L
local notation "𝐖" => lazardUniversalIso.W
local notation "ηL" => lazardUniversalIso.ηL
local notation "ηR" => lazardUniversalIso.ηR

/-- The `MU_*`-module `MU_* = L` itself. -/
abbrev coeffModule : ModuleCat.{0} 𝐋 := ModuleCat.of 𝐋 𝐋

/-- The coefficient pretheory: the constant pretheory with value `MU_* = MU_*(pt)` in every
degree and zero connecting maps. -/
def coeffPretheory :
    TopPair.HomologyPretheory.{0} (ModuleCat.{0} 𝐋) (ComplexShape.down ℤ) where
  Hₚ _ := (Functor.const TopPair.{0}).obj coeffModule
  H _ := (Functor.const TopCat.{0}).obj coeffModule
  iso _ := Iso.refl _
  δ _ _ := 0
  shape_δ _ _ _ := rfl

/-- The coaction `MU_* → MU_*MU ⊗_{MU_*} MU_*`, `a ↦ η_L(a) ⊗ 1`. -/
def coeffCoact : coeffModule ⟶ (ModuleCat.restrictScalars ηL).obj
    ((ModuleCat.extendScalars ηR).obj coeffModule) :=
  ConcreteCategory.ofHom (C := ModuleCat 𝐋) (LinearMap.toSpanSingleton 𝐋
    ((ModuleCat.restrictScalars ηL).obj ((ModuleCat.extendScalars ηR).obj coeffModule))
    ((1 : 𝐖) ⊗ₜ[𝐋, ηR] (1 : 𝐋)))

theorem coeffCoact_apply (a : 𝐋) :
    coeffCoact a = ηL a ⊗ₜ[𝐋, ηR] (1 : 𝐋) := by
  exact (ModuleCat.ExtendScalars.smul_tmul ηR (ηL a) 1 (1 : coeffModule)).trans
    (by rw [mul_one])

theorem coeff_baseChange_tmul {R : Type} [CommRing R] {f f' : 𝐋 →+* R} (φ : 𝐖 →+* R)
    (hL : φ.comp ηL = f) (hR : φ.comp ηR = f') (r : R) (a : 𝐋) :
    lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ hL hR
      (r ⊗ₜ[𝐋, f] a) = (r * f a) ⊗ₜ[𝐋, f'] (1 : 𝐋) := by
  rw [FormalGroup.MoravaETheorySanity.coactionBaseChange_tmul lazardUniversalIso coeffCoact φ hL hR
    a (ηL a) 1 (coeffCoact_apply a), ← hL]
  rfl

theorem tmul_one_eq {R : Type} [CommRing R] (f : 𝐋 →+* R) (r : R) (a : 𝐋) :
    (r * f a) ⊗ₜ[𝐋, f] (1 : 𝐋) = r ⊗ₜ[𝐋, f] a := by
  have h := TensorProduct.smul_tmul (R := 𝐋)
    (M := ↑((ModuleCat.restrictScalars f).obj (ModuleCat.of R R))) (N := 𝐋) a r 1
  rw [mul_comm]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [smul_eq_mul, mul_one]
    rfl

/-- A composite that starts with a zero map commutes with any maps `M → G(F(M))`, for `F` a left
adjoint and `G` a right adjoint. -/
theorem comp_comm_of_eq_zero.{v₁, v₂, u₁, u₂} {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    {F F' : C ⥤ D} {G G' : D ⥤ C} (aF : Adjunction F G') (aG : Adjunction F' G) {M K N : C}
    (ρM : M ⟶ G.obj (F.obj M)) (ρN : N ⟶ G.obj (F.obj N)) (d : M ⟶ K) (e : K ⟶ N)
    (hd : d = 0) : (d ≫ e) ≫ ρN = ρM ≫ G.map (F.map (d ≫ e)) := by
  haveI := aF.isLeftAdjoint
  haveI := aG.isRightAdjoint
  simp only [hd, Limits.zero_comp, Functor.map_zero, Limits.comp_zero]

/-- The coaction of `MU_*MU` on the coefficient pretheory `MU_*`: in every degree `a ↦ a ⊗ 1`
(the unit comodule of the Hopf algebroid `(MU_*, MU_*MU)`). -/
def coeffCoaction : FormalGroup.UniversalFGL.Coaction lazardUniversalIso coeffPretheory where
  coact _ :=
    { app _ := coeffCoact
      naturality _ _ _ := by
        simp only [coeffPretheory, Functor.const_obj_map, Functor.comp_map]
        erw [Category.id_comp] }
  coact_δ i j X := by
    have h := comp_comm_of_eq_zero (C := ModuleCat.{0} 𝐋) (D := ModuleCat.{0} 𝐖)
      (ModuleCat.extendRestrictScalarsAdj ηR) (ModuleCat.extendRestrictScalarsAdj ηL)
      coeffCoact coeffCoact ((coeffPretheory.δ i j).app X)
      ((coeffPretheory.iso j).hom.app (TopPair.proj₂.obj X)) rfl
    exact h
  counit _ _ := by
    refine ModuleCat.ExtendScalars.hom_ext fun a ↦ ?_
    refine (coeff_baseChange_tmul (lazardUniversalIso.classify (𝟙 lazardUniversalFGL.F))
      (lazardUniversalIso.isUniversal _ _ _ (𝟙 lazardUniversalFGL.F)).exists.choose_spec.1
      (lazardUniversalIso.isUniversal _ _ _ (𝟙 lazardUniversalFGL.F)).exists.choose_spec.2.1
      1 a).trans ?_
    exact tmul_one_eq _ 1 a
  coassoc _ _ := by
    intro R _ G G' G'' g g'
    refine ModuleCat.ExtendScalars.hom_ext fun a ↦ ?_
    refine (coeff_baseChange_tmul (lazardUniversalIso.classify (g ≫ g'))
      (lazardUniversalIso.isUniversal R G G'' (g ≫ g')).exists.choose_spec.1
      (lazardUniversalIso.isUniversal R G G'' (g ≫ g')).exists.choose_spec.2.1 1 a).trans ?_
    refine Eq.trans ?_ (congrArg (lazardUniversalIso.coactionBaseChange (M := coeffModule)
      coeffCoact (lazardUniversalIso.classify g')
      (lazardUniversalIso.isUniversal R G' G'' g').exists.choose_spec.1
      (lazardUniversalIso.isUniversal R G' G'' g').exists.choose_spec.2.1)
      (coeff_baseChange_tmul (lazardUniversalIso.classify g)
        (lazardUniversalIso.isUniversal R G G' g).exists.choose_spec.1
        (lazardUniversalIso.isUniversal R G G' g).exists.choose_spec.2.1 1 a)).symm
    refine ((coeff_baseChange_tmul (lazardUniversalIso.classify g')
      (lazardUniversalIso.isUniversal R G' G'' g').exists.choose_spec.1
      (lazardUniversalIso.isUniversal R G' G'' g').exists.choose_spec.2.1 _ 1).trans ?_).symm
    rw [map_one, mul_one]

/-- Coaction-then-base-change maps on `MU_*` compose: both sides send `1 ⊗ a` to `f(a) ⊗ 1`. -/
theorem coeff_baseChange_comp {R : Type} [CommRing R] {f f' f'' : 𝐋 →+* R}
    (φ₁ φ₂ φ₃ : 𝐖 →+* R) (h₁ : φ₁.comp ηL = f) (h₂ : φ₁.comp ηR = f') (h₃ : φ₂.comp ηL = f')
    (h₄ : φ₂.comp ηR = f'') (h₅ : φ₃.comp ηL = f) (h₆ : φ₃.comp ηR = f'') :
    lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₁ h₁ h₂ ≫
      lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₂ h₃ h₄ =
      lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₃ h₅ h₆ := by
  refine ModuleCat.ExtendScalars.hom_ext fun a ↦ ?_
  refine (congrArg (ConcreteCategory.hom
    (lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₂ h₃ h₄))
    (coeff_baseChange_tmul φ₁ h₁ h₂ 1 a)).trans ?_
  refine (coeff_baseChange_tmul φ₂ h₃ h₄ _ 1).trans ?_
  refine Eq.trans ?_ (coeff_baseChange_tmul φ₃ h₅ h₆ 1 a).symm
  rw [map_one, mul_one]

theorem coeff_baseChange_self {R : Type} [CommRing R] {f : 𝐋 →+* R} (φ : 𝐖 →+* R)
    (h₁ : φ.comp ηL = f) (h₂ : φ.comp ηR = f) :
    lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ h₁ h₂ = 𝟙 _ := by
  refine ModuleCat.ExtendScalars.hom_ext fun a ↦ ?_
  exact (coeff_baseChange_tmul φ h₁ h₂ 1 a).trans (tmul_one_eq f 1 a)

/-- The morphism of Landweber theories of the coefficient pretheory induced by a map `m` of
base-changed coefficients. -/
def coeffLandweberHom {R : Type} [CommRing R] {f f' : 𝐋 →+* R}
    (m : (ModuleCat.extendScalars f).obj coeffModule ⟶
      (ModuleCat.extendScalars f').obj coeffModule) :
    coeffPretheory.postcomp (ModuleCat.extendScalars f) ⟶
      coeffPretheory.postcomp (ModuleCat.extendScalars f') where
  homₚ _ :=
    { app _ := m
      naturality _ _ _ := by
        dsimp [TopPair.HomologyPretheory.postcomp, coeffPretheory]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] }
  hom _ :=
    { app _ := m
      naturality _ _ _ := by
        dsimp [TopPair.HomologyPretheory.postcomp, coeffPretheory]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] }
  iso_comm _ := by
    ext X : 2
    simp [TopPair.HomologyPretheory.postcomp, coeffPretheory]
  w _ _ := by
    ext X : 2
    simp [TopPair.HomologyPretheory.postcomp, coeffPretheory]

theorem coeff_baseChange_comp_self {R : Type} [CommRing R] {f f' : 𝐋 →+* R}
    (φ₁ φ₂ : 𝐖 →+* R) (h₁ : φ₁.comp ηL = f) (h₂ : φ₁.comp ηR = f') (h₃ : φ₂.comp ηL = f')
    (h₄ : φ₂.comp ηR = f) :
    lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₁ h₁ h₂ ≫
      lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₂ h₃ h₄ = 𝟙 _ := by
  refine ModuleCat.ExtendScalars.hom_ext fun a ↦ ?_
  refine (congrArg (ConcreteCategory.hom
    (lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact φ₂ h₃ h₄))
    (coeff_baseChange_tmul φ₁ h₁ h₂ 1 a)).trans ?_
  refine (coeff_baseChange_tmul φ₂ h₃ h₄ _ 1).trans ?_
  rw [map_one, mul_one]
  exact tmul_one_eq f 1 a

/-- The equivalence of Landweber theories of the coefficient pretheory induced by `g : F ⟶ G`:
coaction followed by base change along the map classifying `g`. -/
def coeffEquiv {R : Type} [CommRing R] {F G : FormalGroup.FGL R} (g : F ⟶ G) :
    lazardUniversalFGL.landweberTheory coeffPretheory F ≅
      lazardUniversalFGL.landweberTheory coeffPretheory G where
  hom := coeffLandweberHom (lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact
    (lazardUniversalIso.classify g) (lazardUniversalIso.isUniversal R F G g).exists.choose_spec.1
    (lazardUniversalIso.isUniversal R F G g).exists.choose_spec.2.1)
  inv := coeffLandweberHom (lazardUniversalIso.coactionBaseChange (M := coeffModule) coeffCoact
    (lazardUniversalIso.classify (inv g))
    (lazardUniversalIso.isUniversal R G F (inv g)).exists.choose_spec.1
    (lazardUniversalIso.isUniversal R G F (inv g)).exists.choose_spec.2.1)
  hom_inv_id := FormalGroup.MoravaETheorySanity.hom_ext_homₚ fun _ ↦ by
    ext X : 2
    exact coeff_baseChange_comp_self _ _
      (lazardUniversalIso.isUniversal R F G g).exists.choose_spec.1
      (lazardUniversalIso.isUniversal R F G g).exists.choose_spec.2.1
      (lazardUniversalIso.isUniversal R G F (inv g)).exists.choose_spec.1
      (lazardUniversalIso.isUniversal R G F (inv g)).exists.choose_spec.2.1
  inv_hom_id := FormalGroup.MoravaETheorySanity.hom_ext_homₚ fun _ ↦ by
    ext X : 2
    exact coeff_baseChange_comp_self _ _
      (lazardUniversalIso.isUniversal R G F (inv g)).exists.choose_spec.1
      (lazardUniversalIso.isUniversal R G F (inv g)).exists.choose_spec.2.1
      (lazardUniversalIso.isUniversal R F G g).exists.choose_spec.1
      (lazardUniversalIso.isUniversal R F G g).exists.choose_spec.2.1

/-- The Landweber equivalences of the coefficient pretheory over a ring `R`: for every
isomorphism `g : F → G` of (Landweber-exact) formal group laws over `R`, the equivalence
`R ⊗^F MU_* ≅ R ⊗^G MU_*` given by the coaction followed by base change along the map
classifying `g`. -/
def coeffLandweberEquivalence (R : Type) [CommRing R] :
    FormalGroup.UniversalFGL.LandweberEquivalence coeffCoaction R where
  equiv _ _ g := coeffEquiv g
  equiv_eq _ _ _ _ _ := rfl

/-- The Landweber equivalences of the coefficient pretheory over `ℚ` (over which the additive
law is Landweber exact), for every isomorphism of formal group laws over `ℚ`. -/
def rationalLandweberEquivalence :
    FormalGroup.UniversalFGL.LandweberEquivalence coeffCoaction ℚ :=
  coeffLandweberEquivalence ℚ

end Coaction

end HT.Witnesses.AlgebraicTopology.ComplexOriented.MoravaETheory

