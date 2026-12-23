/-
Deligne's weights on a smooth hypercovering, by canonical resolutions.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.FurtherNotions.DeligneWeights.Godement

/-!
# Deligne's weights on a smooth hypercovering

Let `X` be a complex variety with the points `M`, and let the smooth varieties `U_p` be a proper
hypercovering of `X`, with the inclusions `j_p : U_p → X_p` in smooth projective varieties and
normal crossings at infinity.  The cohomology of `M` is that of the total complex `K` of the
complexes `RΓ(X_p, R j_p_* ℚ)`.  The subcomplexes `W_m K` belong to the canonical truncations of the
complexes `R j_p_* ℚ` to the degrees `≤ m + p`, and Deligne's `W_k H^i(M; ℚ)` is the image of
`H^i(W_(k - i) K)`.

The derived functors `R j_p_*` and `RΓ` are formed here with Godement's canonical resolutions.  A
singular cocycle of `M` and a cocycle of `K` are compared in the total complex that arises in the
same way from the singular cochains in place of the constants.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.deligneWeightFiltration H i`: Deligne's filtration `W` of
  `H^i(M; ℚ)`.
* `FurtherNotions.CompactifiedHypercovering.cechWeightFiltration H`: the filtration by Čech cochains,
  from which the weight filtration of this library is taken.
* `Module.Grassmannian.SmoothTruncation.pullbackKernel D i`: the classes of a projective variety
  that vanish on a semi-simplicial variety over it.
-/

open AlgebraicTopology CategoryTheory Limits Opposite TopCat TopologicalSpace

noncomputable section

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherNotions

open Godement

/-- A contravariant functor on spaces gives a presheaf on each space `S`. -/
def onOpens (F : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ) (S : TopCat.{0}) : Coefficients S :=
  (Opens.toTopCat S).op ⋙ F

/-- The sections of these presheaves are pulled back along continuous maps. -/
def onOpensMap (F : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ) {S T : TopCat.{0}} (f : S ⟶ T) :
    onOpens F T ⟶ (Presheaf.pushforward _ f).obj (onOpens F S) where
  app V := F.map (TopCat.ofHom (f.hom.restrictPreimage V.unop)).op
  naturality V _ i := (F.map_comp _ _).symm.trans (F.map_comp
    (TopCat.ofHom (f.hom.restrictPreimage V.unop)).op
    ((Opens.toTopCat S).map ((Opens.map f).map i.unop)).op)

/-- The constants `ℚ`. -/
abbrev rationals : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ := (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The singular cochains of degree `q`. -/
def singularCochains (q : ℕ) : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj S := ModuleCat.of ℚ (singularCochain S.unop ℚ q)
  map f := ModuleCat.ofHom (singularCochainMap ℚ ℚ q f.unop.hom)

/-- The coboundary of the singular cochains. -/
def singularDifferential (q : ℕ) : singularCochains q ⟶ singularCochains (q + 1) where
  app S := ModuleCat.ofHom (singularCoboundary ℚ S.unop ℚ q)

/-- The constants as singular cochains of degree `0`. -/
def constants : rationals ⟶ singularCochains 0 where
  app S := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The compactification `X_p` of the level `p`. -/
abbrev level (p : Fin (r + 1)) : TopCat.{0} := TopCat.of (H.levels.obj p).points

/-- The faces of the compactifications. -/
abbrev levelFace (p : ℕ) (hp : p + 1 < r + 1) (j : Fin (p + 2)) :
    H.level ⟨p + 1, hp⟩ ⟶ H.level ⟨p, Nat.lt_of_succ_lt hp⟩ :=
  TopCat.ofHom ⟨H.levels.face p hp j, H.levels.continuous_face p hp j⟩

section

variable {H} {G G' : ∀ p, ℕ → Coefficients (H.level p)}

/-- The **total complex** of the complexes `RΓ(X_p, G_p)`, for a complex of presheaves `G_p` on each
`X_p`: for all `p`, `a` and `b` a global section of the term `a` of the canonical resolution of the
term `b` of `G_p`. -/
abbrev Sections (G : ∀ p, ℕ → Coefficients (H.level p)) : Type :=
  ∀ (p : Fin (r + 1)) (a b : ℕ), ((power (a + 1)).obj (G p b)).obj (op ⊤)

/-- The section with the indices `p`, `a` and `b`. -/
def entry (p : Fin (r + 1)) (a b : ℕ) :
    Sections G →ₗ[ℚ] ((power (a + 1)).obj (G p b)).obj (op ⊤) :=
  LinearMap.proj b ∘ₗ LinearMap.proj a ∘ₗ LinearMap.proj p

/-- Maps `φ` of the presheaves give a map of the total complexes. -/
def sectionMap (φ : ∀ p b, G p b ⟶ G' p b) : Sections G →ₗ[ℚ] Sections G' :=
  LinearMap.pi fun p => LinearMap.pi fun a => LinearMap.pi fun b =>
    (((power (a + 1)).map (φ p b)).app (op ⊤)).hom ∘ₗ entry p a b

/-- The differentials `d` of the complexes `G_p`. -/
def innerCoboundary (d : ∀ p b, G p b ⟶ G p (b + 1)) : Sections G →ₗ[ℚ] Sections G :=
  LinearMap.pi fun p => LinearMap.pi fun a => LinearMap.pi fun
    | 0 => 0
    | b + 1 => (((power (a + 1)).map (d p b)).app (op ⊤)).hom ∘ₗ entry p a b

/-- The differentials of the canonical resolutions. -/
def outerCoboundary : Sections G →ₗ[ℚ] Sections G :=
  LinearMap.pi fun p => LinearMap.pi fun
    | 0 => 0
    | a + 1 => LinearMap.pi fun b =>
      (((differential (a + 1)).app (G p b)).app (op ⊤)).hom ∘ₗ entry p a b

/-- The alternating sum of the pull-backs `f` along the faces. -/
def levelCoboundary (f : ∀ p hp j b, G ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
    (Presheaf.pushforward _ (H.levelFace p hp j)).obj (G ⟨p + 1, hp⟩ b)) :
    Sections G →ₗ[ℚ] Sections G :=
  LinearMap.pi fun
    | ⟨0, _⟩ => 0
    | ⟨p + 1, hp⟩ => LinearMap.pi fun a => LinearMap.pi fun b => ∑ j : Fin (p + 2),
      (-1 : ℚ) ^ (j : ℕ) • ((along _ (f p hp j b) (a + 1)).app (op ⊤)).hom ∘ₗ
        entry ⟨p, Nat.lt_of_succ_lt hp⟩ a b

/-- The **coboundary of the total complex** is the sum of these three, with signs. -/
def totalCoboundary (d : ∀ p b, G p b ⟶ G p (b + 1))
    (f : ∀ p hp j b, G ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
      (Presheaf.pushforward _ (H.levelFace p hp j)).obj (G ⟨p + 1, hp⟩ b)) :
    Sections G →ₗ[ℚ] Sections G :=
  LinearMap.pi fun p => LinearMap.pi fun a => LinearMap.pi fun b =>
    entry p a b ∘ₗ innerCoboundary d + (-1 : ℚ) ^ b • entry p a b ∘ₗ outerCoboundary +
      (-1 : ℚ) ^ (a + b) • entry p a b ∘ₗ levelCoboundary f

/-- The part of the total complex that belongs to the **canonical truncations** of the complexes
`G_p` to the degrees `≤ m + p`: all sections for `b < m + p`, those of the kernel of `d` for
`b = m + p`, and zero for `b > m + p`. -/
def sectionTruncation (d : ∀ p b, G p b ⟶ G p (b + 1)) (m : ℤ) : Submodule ℚ (Sections G) :=
  Submodule.pi Set.univ fun p => Submodule.pi Set.univ fun a => Submodule.pi Set.univ fun b =>
    if b < m + (p : ℕ) then ⊤ else if b = m + (p : ℕ) then
      LinearMap.range (((power (a + 1)).map (kernel.ι (d p b))).app (op ⊤)).hom else ⊥

/-- Truncations to more degrees are larger. -/
theorem sectionTruncation_mono (d : ∀ p b, G p b ⟶ G p (b + 1)) : Monotone (sectionTruncation d) :=
  fun m n h => Submodule.pi_mono fun p _ => Submodule.pi_mono fun a _ =>
    Submodule.pi_mono fun b _ => by
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

end

/-- The inclusion `j_p` of `U_p` in its compactification. -/
def inclusion (p : Fin (r + 1)) : TopCat.of (H.openPart p) ⟶ H.level p :=
  TopCat.ofHom ⟨fun y => y.1.1, by fun_prop⟩

section

variable (F : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ)

/-- The complex `R j_p_* F`, the direct image of the canonical resolution of `F` on `U_p`. -/
def directImage (p : Fin (r + 1)) (b : ℕ) : Coefficients (H.level p) :=
  (Presheaf.pushforward _ (H.inclusion p)).obj ((power (b + 1)).obj (onOpens F _))

/-- Its differential. -/
def directImageDifferential (p : Fin (r + 1)) (b : ℕ) :
    H.directImage F p b ⟶ H.directImage F p (b + 1) :=
  (Presheaf.pushforward _ (H.inclusion p)).map ((differential (b + 1)).app (onOpens F _))

/-- Its pull-back along the faces. -/
def directImageFace (p : ℕ) (hp : p + 1 < r + 1) (j : Fin (p + 2)) (b : ℕ) :
    H.directImage F ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
      (Presheaf.pushforward _ (H.levelFace p hp j)).obj (H.directImage F ⟨p + 1, hp⟩ b) :=
  (Presheaf.pushforward _ (H.inclusion _)).map
    (along _ (onOpensMap F (TopCat.ofHom (H.openPartFace p hp j))) (b + 1))

/-- The coboundary of the total complex of the complexes `RΓ(X_p, R j_p_* F)`. -/
def coefficientCoboundary : Sections (H.directImage F) →ₗ[ℚ] Sections (H.directImage F) :=
  totalCoboundary (H.directImageDifferential F) (H.directImageFace F)

end

/-- A map of coefficients gives a map of these total complexes. -/
def coefficientMap {F F' : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ} (φ : F ⟶ F') :
    Sections (H.directImage F) →ₗ[ℚ] Sections (H.directImage F') :=
  sectionMap fun p b => (Presheaf.pushforward _ (H.inclusion p)).map
    ((power (b + 1)).map (Functor.whiskerLeft (Opens.toTopCat _).op φ))

/-- The total complex for the complex of the singular cochains. -/
abbrev SingularSections : Type := ∀ q, Sections (H.directImage (singularCochains q))

/-- Its coboundary. -/
def singularSectionsCoboundary : H.SingularSections →ₗ[ℚ] H.SingularSections :=
  LinearMap.pi fun
    | 0 => H.coefficientCoboundary _ ∘ₗ LinearMap.proj 0
    | q + 1 => H.coefficientMap (singularDifferential q) ∘ₗ LinearMap.proj q +
        (-1 : ℚ) ^ (q + 1) • H.coefficientCoboundary _ ∘ₗ LinearMap.proj (q + 1)

/-- The pull-back of the singular cochains of `M` to `U_0`, as elements of this complex. -/
def singularPullback (i : ℕ) : singularCochain M ℚ i →ₗ[ℚ] H.SingularSections :=
  LinearMap.single ℚ (fun q => Sections (H.directImage (singularCochains q))) i ∘ₗ
    LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ
      (((toGerms _).app (H.directImage (singularCochains i) 0 0)).app (op ⊤)).hom ∘ₗ
        (((toGerms _).app (onOpens (singularCochains i) _)).app (op ⊤)).hom ∘ₗ
          singularCochainMap ℚ ℚ i ⟨fun y => y.1.1.2, by fun_prop⟩

/-- **Deligne's weights**: the classes of `H^i(M; ℚ)` of weight at most `k` on the hypercovering
`H`. They are the classes of the singular cocycles whose pull-back to `U_0` is cohomologous to a
cocycle of the total complex `K` of the complexes `RΓ(X_p, R j_p_* ℚ)` with values in the canonical
truncations to the degrees `≤ k - i + p`. -/
def deligneWeightLE (i : ℕ) (k : ℤ) : Submodule ℚ (singularCohomologyB ℚ M ℚ i) :=
  ((((sectionTruncation (H.directImageDifferential rationals) (k - i) ⊓
        LinearMap.ker (H.coefficientCoboundary rationals)).map
          (LinearMap.single ℚ _ 0 ∘ₗ H.coefficientMap constants)) ⊔
      LinearMap.range H.singularSectionsCoboundary).comap
    (H.singularPullback i ∘ₗ (singularCocyclesB ℚ M ℚ i).subtype)).map (Submodule.mkQ _)

/-- A class of weight at most `k` has weight at most `l` for every `l ≥ k`. -/
theorem deligneWeightLE_mono (i : ℕ) : Monotone (H.deligneWeightLE i) := fun _ _ h =>
  Submodule.map_mono (Submodule.comap_mono (sup_le_sup_right (Submodule.map_mono (inf_le_inf_right _
    (sectionTruncation_mono _ (sub_le_sub_right h _)))) _))

/-- **Deligne's weight filtration** `W` of the cohomology `H^i(M; ℚ)` of the variety `X` with the
points `M`, from the hypercovering `H` of `X`: the step `W_k` is the image of `H^i(W_(k - i) K)`,
where the subcomplex `W_m K` of the total complex `K` of the complexes `RΓ(X_p, R j_p_* ℚ)` has in
the level `p` the canonical truncation of `R j_p_* ℚ` to the degrees `≤ m + p`.

See more: Deligne, Théorie de Hodge III (1974), 8.1.12 and 8.2.2
Convention: `H^i` for `i < r` needs only the levels `0, …, r`; for `i ≥ r` the filtration is not Deligne's. Weights are naturals. Godement's resolutions give `RΓ` and `R j_*`. Cohomology is singular; classes are compared in the total complex of the singular cochains. -/
def deligneWeightFiltration (i : ℕ) : IncreasingFiltration ℚ (singularCohomologyB ℚ M ℚ i) where
  toFun k := H.deligneWeightLE i k
  monotone _ _ h := H.deligneWeightLE_mono i (Int.ofNat_le.2 h)

/-- The **weight filtration by Čech cochains** of the cohomology `H^i(M; ℚ)` of the variety `X` with
the points `M`, from the hypercovering `H` of `X` with the levels `0, …, i + 1`.  A class has weight
at most `k` when the pull-back to `U_0` of a cocycle of the class is cohomologous, among the Čech
cochains of all `X_p` with values in the singular cochains of `U_p`, to a cochain whose values near
each point belong to the canonical truncations of `R j_p_* ℚ` to the degrees `≤ k - i + p`.

See more: Deligne, Théorie de Hodge III (1974), 8.1.12 and 8.2.2
Convention: `RΓ` is given by Čech cochains for the coverings by a neighbourhood of each point, and `R j_p_* ℚ` by the singular cochains of `U_p`. Weights are naturals. -/
def cechWeightFiltration {i : ℕ} (H : CompactifiedHypercovering X (i + 1)) :
    IncreasingFiltration ℚ (singularCohomologyB ℚ M ℚ i) where
  toFun := H.weightLE
  monotone := H.weightLE_mono

end CompactifiedHypercovering

end FurtherNotions

/-- The **kernel of the pull-back** of the cohomology of the projective variety `Z` to the
semi-simplicial variety `D` over `Z`.

See more: standard textbooks
Convention: the cohomology of a semi-simplicial variety is that of its realisation. -/
def Module.Grassmannian.SmoothTruncation.pullbackKernel {V : Type} [AddCommGroup V] [Module ℂ V]
    {a b r : ℕ} {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (D : SmoothTruncation Z r)
    (i : ℕ) : Submodule ℚ (singularCohomologyB ℚ Z ℚ i) :=
  LinearMap.ker (singularCohomologyB.map ℚ ℚ i D.realisationMap)
