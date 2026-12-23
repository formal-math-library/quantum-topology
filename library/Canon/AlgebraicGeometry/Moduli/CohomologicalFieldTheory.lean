import Canon.AlgebraicTopology.SingularCohomology.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

universe u

open CategoryTheory Simplicial Opposite TopCat

noncomputable section

/-- Gluing data of surface moduli: for each `(g, n)` a space `M(g, n)` of surfaces of genus `g`
with `n` labelled points (or boundary circles), the relabelling action of `Sₙ` (`σ` gives the point
labelled `i` the label `σ i`), the separating gluing `M(g₁, n₁+1) × M(g₂, n₂+1) → M(g₁+g₂, n₁+n₂)`
of the last point of the first surface to the last point of the second (the others labelled
first-surface first), and the non-separating gluing `M(g, n+2) → M(g+1, n)` of the last two
points, subject to the laws of gluing surfaces: gluing is equivariant, does not see the order of
the two glued points, and gluings performed in either order agree.

See more: teleman-five-lectures-tft p.5
Convention: the spaces are the bases of any system of families of surfaces, closed under gluing; the laws are those of the cyclic operad of the strata with self-gluing, holding strictly; no unit, forgetful maps or conditions at unstable `(g, n)`. -/
structure ModularGluingData where
  /-- The space `M(g, n)`. -/
  space : ℕ → ℕ → TopCat.{u}
  /-- Relabelling of the marked points by a permutation. -/
  relabel {g n : ℕ} : Equiv.Perm (Fin n) → (space g n ⟶ space g n)
  /-- The separating gluing map. -/
  glueSep {g n g₁ n₁ g₂ n₂ : ℕ} : g₁ + g₂ = g → n₁ + n₂ = n →
    (TopCat.of (space g₁ (n₁ + 1) × space g₂ (n₂ + 1)) ⟶ space g n)
  /-- The non-separating gluing map. -/
  glueNonsep {g n g' : ℕ} : g' + 1 = g → (space g' (n + 2) ⟶ space g n)
  /-- Relabelling by the identity is the identity. -/
  relabel_one (g n : ℕ) : relabel (g := g) (1 : Equiv.Perm (Fin n)) = 𝟙 _
  /-- Relabelling is a left action. -/
  relabel_mul (g n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    relabel (g := g) (σ * τ) = relabel τ ≫ relabel σ
  /-- Separating gluing is equivariant: relabelling the free labels of the two factors, then
  gluing, is gluing, then relabelling by the block permutation. -/
  relabel_glueSep {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    TopCat.ofHom ((relabel (g := g₁) (finSumFinEquiv.permCongr (σ₁.sumCongr 1))).hom.prodMap
        (relabel (g := g₂) (finSumFinEquiv.permCongr (σ₂.sumCongr 1))).hom) ≫ glueSep h h' =
      glueSep h h' ≫ relabel ((finSumFinEquiv.trans (finCongr h')).permCongr (σ₁.sumCongr σ₂))
  /-- Non-separating gluing is equivariant under relabelling of the free labels. -/
  relabel_glueNonsep {g n g' : ℕ} (h : g' + 1 = g) (σ : Equiv.Perm (Fin n)) :
    relabel (finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2)))) ≫ glueNonsep h =
      glueNonsep h ≫ relabel σ
  /-- The two ends of a non-separating node may be exchanged. -/
  glueNonsep_swap {g n g' : ℕ} (h : g' + 1 = g) :
    relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) ≫ glueNonsep h = glueNonsep h
  /-- The two factors of a separating gluing may be exchanged (and the label blocks with them). -/
  glueSep_comm {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hc : g₂ + g₁ = g)
      (hc' : n₂ + n₁ = n) :
    glueSep h h' = TopCat.ofHom ContinuousMap.prodSwap ≫ glueSep hc hc' ≫
      relabel ((finSumFinEquiv.trans (finCongr hc')).symm.trans
        ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr h'))))
  /-- Two non-separating gluings commute. -/
  glueNonsep_glueNonsep {g n g' g'' : ℕ} (h₁ : g'' + 1 = g') (h₂ : g' + 1 = g) :
    relabel (Equiv.swap ⟨n, by omega⟩ ⟨n + 2, by omega⟩ *
        Equiv.swap ⟨n + 1, by omega⟩ ⟨n + 3, by omega⟩) ≫
      glueNonsep (n := n + 2) h₁ ≫ glueNonsep h₂ = glueNonsep (n := n + 2) h₁ ≫ glueNonsep h₂
  /-- A separating and a non-separating gluing commute: glue the factors, then two points of the
  second factor to each other; or glue those two points first. -/
  glueSep_glueNonsep {g n g₁ n₁ g₂ n₂ g₁₂ g₂' : ℕ} (h : g₁ + g₂ = g₁₂)
      (h' : n₁ + (n₂ + 2) = n + 2) (hg : g₁₂ + 1 = g) (hg₂ : g₂ + 1 = g₂') (hg' : g₁ + g₂' = g)
      (hn : n₁ + n₂ = n) :
    glueSep h h' ≫ glueNonsep hg =
      TopCat.ofHom ((ContinuousMap.id _).prodMap (relabel (Equiv.swap ⟨n₂, by omega⟩
          ⟨n₂ + 1, by omega⟩ * Equiv.swap ⟨n₂ + 1, by omega⟩ ⟨n₂ + 2, by omega⟩) ≫
        glueNonsep (n := n₂ + 1) hg₂).hom) ≫ glueSep hg' hn
  /-- A separating and a non-separating gluing joining the same two components commute: glue the
  last points of the two factors, then the second-to-last point of each factor to each other
  (after moving the first factor's one to the last-but-one slot); or exchange the roles of the
  last two points on each factor. -/
  glueSep_glueNonsep_cross {g g₁₂ g₁ g₂ n₁ n₂ : ℕ} (h : g₁ + g₂ = g₁₂)
      (h' : n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 2) (hg : g₁₂ + 1 = g) :
    glueSep h h' ≫ relabel (Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩)⁻¹ ≫
        glueNonsep (n := n₁ + n₂) hg =
      TopCat.ofHom
          ((relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom.prodMap
            (relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom) ≫
        glueSep h h' ≫ relabel (Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩)⁻¹ ≫
          glueNonsep (n := n₁ + n₂) hg
  /-- Two separating gluings commute: glue the first factor to the second, then the result to
  the third; or glue the second to the third first. -/
  glueSep_assoc {g n g₁ n₁ g₂ n₂ g₃ n₃ g₁₂ m₁₂ g₂₃ m₂₃ : ℕ} (hA : g₁ + g₂ = g₁₂)
      (hA' : n₁ + (n₂ + 1) = m₁₂ + 1) (hB : g₁₂ + g₃ = g) (hB' : m₁₂ + n₃ = n)
      (hC : g₂ + g₃ = g₂₃) (hC' : n₂ + 1 + n₃ = m₂₃ + 1) (hD : g₁ + g₂₃ = g)
      (hD' : n₁ + m₂₃ = n) :
    TopCat.ofHom ((glueSep hA hA').hom.prodMap (ContinuousMap.id _)) ≫ glueSep hB hB' =
      TopCat.ofHom ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩ ≫
        TopCat.ofHom ((ContinuousMap.id _).prodMap (TopCat.ofHom
            ((relabel (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom.prodMap
              (ContinuousMap.id _)) ≫ glueSep hC hC' ≫
            relabel (Fin.cycleIcc ⟨n₂, by omega⟩ (Fin.last m₂₃))⁻¹).hom) ≫ glueSep hD hD'

/-- The boundary of `M(g, n)`: the union of the images of the gluing maps into it, composed with
all relabellings (the curves with a node, the divisor `D_S` for every way `S` of distributing the
labels). See more: teleman-five-lectures-tft, §1.15, unnumbered.
Catalogue: qt-def-deligne-mumford-compactification-of-the-moduli-of-curves. -/
def ModularGluingData.boundary (G : ModularGluingData.{u}) (g n : ℕ) : Set (G.space g n) :=
  (⋃ (g₁ : ℕ) (n₁ : ℕ) (g₂ : ℕ) (n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (σ : Equiv.Perm (Fin n)), Set.range (G.glueSep h h' ≫ G.relabel σ)) ∪
    ⋃ (g' : ℕ) (h : g' + 1 = g) (σ : Equiv.Perm (Fin n)),
      Set.range (G.glueNonsep (n := n) h ≫ G.relabel σ)

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Insert `x` in the last slot: `(evalLast x f) v = f (v, x)`.
See more: teleman-five-lectures-tft, §1.15, unnumbered.
Catalogue: qt-def-cohomological-field-theory-cohft. -/
def MultilinearMap.evalLast {n : ℕ} (x : V) (f : MultilinearMap K (fun _ : Fin (n + 1) => V) K) :
    MultilinearMap K (fun _ : Fin n => V) K :=
  (LinearMap.applyₗ (R := K) x).compMultilinearMap f.curryRight

/-- Notation plumbing: `evalLast x f` is `f` with `x` in the last slot. -/
@[simp] theorem MultilinearMap.evalLast_apply {n : ℕ} (x : V)
    (f : MultilinearMap K (fun _ : Fin (n + 1) => V) K) (v : Fin n → V) :
    f.evalLast x v = f (Fin.snoc v x) := rfl

/-- The Alexander–Whitney cross product of graded cochains on `A` and `B`, paired by `m`:
`(α × β)(σ) = ∑_{p+q=k} m (α_p (front p-face of pr₁ σ)) (β_q (back q-face of pr₂ σ))`.
See more: teleman-five-lectures-tft, §1.15, unnumbered.
Catalogue: qt-def-cohomological-field-theory-cohft. -/
def TopCat.crossCochain {A B : TopCat.{u}} {W₁ W₂ W : Type*} [AddCommGroup W₁] [AddCommGroup W₂]
    [AddCommGroup W] (m : W₁ → W₂ → W) (α : ∀ p, A.SimplexCochain W₁ p)
    (β : ∀ q, B.SimplexCochain W₂ q) (k : ℕ) : (TopCat.of (A × B)).SimplexCochain W k :=
  fun σ => ∑ p : Fin (k + 1),
    m (α p ((toSSet.obj A).map (SimplexCategory.mkHom (⟨fun i => ⟨i, by
          have := i.2; have := p.2; omega⟩, fun _ _ h => h⟩ : Fin (p + 1) →o Fin (k + 1))).op
        ((toSSet.map (TopCat.ofHom ContinuousMap.fst)).app (op ⦋k⦌) σ)))
      (β (k - p) ((toSSet.obj B).map (SimplexCategory.mkHom (⟨fun i => ⟨i + p, by
          have := i.2; have := p.2; omega⟩, fun a b (h : (a : ℕ) ≤ b) => Nat.add_le_add_right h _⟩ :
            Fin (k - p + 1) →o Fin (k + 1))).op
        ((toSSet.map (TopCat.ofHom ContinuousMap.snd)).app (op ⦋k⦌) σ)))

/-- A cohomological field theory over gluing data `G` (Teleman's naive CohFT when `G` is the
system of bases of surface bundles): `V = Z(S¹)` with a symmetric pairing `η` whose inverse is
`∑ᵢ xᵢ ⊗ yᵢ` (so `η` is perfect and `V` finite projective), and classes `Ω_{g,n}` of all degrees
`k` in `H^k(M(g, n); (V*)^{⊗n})` (cocycles), such that, up to coboundaries,
`σ^* Ω = Ω ∘ σ`, the separating pullback of `Ω_{g,n}` is the cross product of `Ω_{g₁,n₁+1}`
and `Ω_{g₂,n₂+1}` contracted with `η⁻¹`, and the non-separating pullback is `Ω_{g-1,n+2}`
contracted with `η⁻¹`. Teleman's `Hom(V^{⊗p}, V^{⊗q})` is `(V*)^{⊗(p+q)}` with `q` slots
raised by `η`.

Over the Deligne–Mumford spaces `M̄_{g,n}` of stable curves this is weaker than a Kontsevich–Manin
theory: `V` is ungraded, no homogeneity is imposed, and there is no flat identity with its
compatibility with forgetful maps. See more: teleman-five-lectures-tft, §1.15, unnumbered.
Catalogue: qt-def-cohomological-field-theory-cohft. -/
structure CohomologicalFieldTheory (G : ModularGluingData.{u}) (K V : Type*) [CommRing K]
    [AddCommGroup V] [Module K V] where
  /-- The pairing `η` on `V`. -/
  pairing : LinearMap.BilinForm K V
  /-- `η` is symmetric. -/
  pairing_comm (v w : V) : pairing v w = pairing w v
  /-- The number of terms of the copairing. -/
  rank : ℕ
  /-- The copairing `η⁻¹ = ∑ᵢ xᵢ ⊗ yᵢ`. -/
  copairing : Fin rank → V × V
  /-- `∑ᵢ xᵢ ⊗ yᵢ` inverts `η`: `∑ᵢ η(v, xᵢ) yᵢ = v`. -/
  copairing_spec (v : V) : ∑ i, pairing v (copairing i).1 • (copairing i).2 = v
  /-- The degree-`k` component of `Ω_{g,n}`. -/
  cochain (g n k : ℕ) : (G.space g n).SimplexCochain (MultilinearMap K (fun _ : Fin n => V) K) k
  /-- Each `Ω_{g,n}` is a cocycle. -/
  cochain_mem (g n k : ℕ) : cochain g n k ∈ (G.space g n).singularCocycles _ k
  /-- `Sₙ`-equivariance: `σ^* Ω = Ω ∘ σ` up to coboundaries. -/
  relabel_sub_mem (g n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    pullCochain _ (G.relabel σ) k (cochain g n k) - (fun s => (cochain g n k s).domDomCongr σ) ∈
      (G.space g n).singularCoboundaries _ k
  /-- Separating factorisation, up to coboundaries. -/
  glueSep_sub_mem {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (k : ℕ) :
    pullCochain _ (G.glueSep h h') k (cochain g n k) -
      crossCochain (fun f₁ f₂ => ∑ i, ((LinearMap.mul' K K).compMultilinearMap
          ((f₁.evalLast (copairing i).1).domCoprod (f₂.evalLast (copairing i).2))).domDomCongr
          (finSumFinEquiv.trans (finCongr h')))
        (cochain g₁ (n₁ + 1)) (cochain g₂ (n₂ + 1)) k ∈ singularCoboundaries _ _ k
  /-- Non-separating factorisation, up to coboundaries. -/
  glueNonsep_sub_mem {g n g' : ℕ} (h : g' + 1 = g) (k : ℕ) :
    pullCochain _ (G.glueNonsep h) k (cochain g n k) -
      (fun s => ∑ i, ((cochain g' (n + 2) k s).evalLast (copairing i).2).evalLast (copairing i).1)
      ∈ singularCoboundaries _ _ k

/-- The quantum product of a cohomological field theory at a point `s` of `M(0, 3)`: the genus-0
three-point degree-0 class with its last index raised, `a ∗ b = ∑ᵢ Ω_{0,3}(a, b, xᵢ) yᵢ`, so
`η(a ∗ b, c) = Ω_{0,3}(a, b, c)`. For the Gromov–Witten theory of `X` with `H^odd(X) = 0`
(`V = H*(X; Λ)`, all even) this is quantum cohomology. `V` is ungraded, so over the
Deligne–Mumford spaces the product is commutative without signs: `X` with odd cohomology
(e.g. `T²`) is not covered. See more: teleman-five-lectures-tft, §1.16, unnumbered.
Catalogue: qt-def-quantum-cohomology-ring. -/
def CohomologicalFieldTheory.quantumProduct {G : ModularGluingData.{u}}
    (F : CohomologicalFieldTheory G K V) (s : (toSSet.obj (G.space 0 3)) _⦋0⦌) :
    MultilinearMap K (fun _ : Fin 2 => V) V :=
  ∑ i, ((F.cochain 0 3 0 s).evalLast (F.copairing i).1).smulRight (F.copairing i).2
