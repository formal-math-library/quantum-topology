/-
The gluing and forgetful maps of the Deligne–Mumford spaces.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Maps
import Canon.Lemmas.FurtherTheory.DeligneMumford.PointSection

/-!
# The maps of the Deligne–Mumford spaces

The spaces `M̄_{g,n}` of stable curves with their continuous maps: relabelling of the marked
points, gluing of two marked points on different curves or on one, gluing along a stable graph,
forgetting the last marked point, and the sections of the forgetful map.  Each is the only map
that does to the classes of curves what its name says.

## Main definitions

* `DeligneMumford.gluing`: the spaces with relabelling and gluing.
* `DeligneMumford.glueGraph`: the gluing map of a stable graph.
* `DeligneMumford.forget`: the forgetful map.
* `DeligneMumford.pointSection`: the section of the forgetful map at a marked point.
-/

open StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- Relabelling: the marked point with label `i` gets the label `σ i`. -/
def relabel (σ : Equiv.Perm (Fin n)) : C(Moduli g n, Moduli g n) :=
  (existsUnique_relabel σ).choose

/-- Separating gluing: the last marked points of two curves become a node, and the other marked
points keep their order, those of the first curve first. -/
def glueSep {g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g n) :=
  (existsUnique_glueSep h h').choose

/-- Non-separating gluing: the last two marked points of a curve become a node. -/
def glueNonsep {g' : ℕ} (h : g' + 1 = g) : C(Moduli g' (n + 2), Moduli g n) :=
  (existsUnique_glueNonsep h).choose

/-- Relabelling is the gluing map of one curve along nothing. -/
theorem relabel_eq (σ : Equiv.Perm (Fin n)) : relabel σ = relabelMap g σ :=
  (existsUnique_relabel σ).unique (existsUnique_relabel σ).choose_spec.1 fun _ _ => relabelMap_eq

/-- The two descriptions of the separating gluing map agree. -/
theorem glueSep_eq {g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    glueSep h h' = glueSepMap h h' :=
  (existsUnique_glueSep h h').unique (existsUnique_glueSep h h').choose_spec.1 fun _ _ =>
    glueSepMap_eq (gs := fun b => cond b g₂ g₁) (ns := fun b => cond b n₂ n₁) h h'

/-- The two descriptions of the non-separating gluing map agree. -/
theorem glueNonsep_eq {g' : ℕ} (h : g' + 1 = g) :
    glueNonsep (n := n) h = glueNonsepMap h :=
  (existsUnique_glueNonsep h).unique (existsUnique_glueNonsep h).choose_spec.1 fun _ _ =>
    glueNonsepMap_eq h

/-- The **Deligne–Mumford spaces** `M̄_{g,n}` of stable curves with relabelling of the marked
points, the map that joins the last marked points of two curves to a node and the map that so
joins the last two marked points of one curve. -/
abbrev gluing : ModularGluingData.{1} where
  space g n := TopCat.of (Moduli g n)
  relabel σ := TopCat.ofHom (relabel σ)
  glueSep h h' := TopCat.ofHom (glueSep h h')
  glueNonsep h := TopCat.ofHom (glueNonsep h)
  relabel_one g n := by
    simp only [relabel_eq]
    exact gluingData.relabel_one g n
  relabel_mul g n σ τ := by
    simp only [relabel_eq]
    exact gluingData.relabel_mul g n σ τ
  relabel_glueSep h h' σ₁ σ₂ := by
    simp only [relabel_eq, glueSep_eq]
    exact gluingData.relabel_glueSep h h' σ₁ σ₂
  relabel_glueNonsep h σ := by
    simp only [relabel_eq, glueNonsep_eq]
    exact gluingData.relabel_glueNonsep h σ
  glueNonsep_swap h := by
    simp only [relabel_eq, glueNonsep_eq]
    exact gluingData.glueNonsep_swap h
  glueSep_comm h h' hc hc' := by
    simp only [relabel_eq, glueSep_eq]
    exact gluingData.glueSep_comm h h' hc hc'
  glueNonsep_glueNonsep h₁ h₂ := by
    simp only [relabel_eq, glueNonsep_eq]
    exact gluingData.glueNonsep_glueNonsep h₁ h₂
  glueSep_glueNonsep h h' hg hg₂ hg' hn := by
    simp only [relabel_eq, glueSep_eq, glueNonsep_eq]
    exact gluingData.glueSep_glueNonsep h h' hg hg₂ hg' hn
  glueSep_glueNonsep_cross h h' hg := by
    simp only [relabel_eq, glueSep_eq, glueNonsep_eq]
    exact gluingData.glueSep_glueNonsep_cross h h' hg
  glueSep_assoc hA hA' hB hB' hC hC' hD hD' := by
    simp only [relabel_eq, glueSep_eq]
    exact gluingData.glueSep_assoc hA hA' hB hB' hC hC' hD hD'

/-- The **gluing map** `ξ_Γ : ∏ M̄_{g(v),n(v)} → M̄_{g,n}` of a stable graph: one curve for every
vertex, whose marked points are joined to nodes along the edges. -/
def glueGraph (Γ : StableGraph g n) : C(∀ v, Moduli (Γ.genus v) (Γ.valence v), Moduli g n) :=
  (existsUnique_glueGraph Γ).choose

/-- The **forgetful map** `M̄_{g,n+1} → M̄_{g,n}`: it forgets the last marked point and contracts
the component that becomes unstable. -/
def forget (h : 2 < 2 * g + n) : C(Moduli g (n + 1), Moduli g n) :=
  (existsUnique_forget h).choose

/-- The map forgetting the last `m` marked points. -/
def forgetMany (h : 2 < 2 * g + n) : ∀ m, C(Moduli g (n + m), Moduli g n)
  | 0 => ContinuousMap.id _
  | m + 1 => (forgetMany h m).comp (forget (n := n + m) (by omega))

/-- The **section** `M̄_{g,n} → M̄_{g,n+1}` of the forgetful map at the `i`-th marked point: it
glues a sphere with three marked points to this point, and the two other points of the sphere take
the label `i` and the new last label. -/
def pointSection (i : Fin n) : C(Moduli g n, Moduli g (n + 1)) :=
  (existsUnique_pointSection i).choose

end FurtherTheory.DeligneMumford
