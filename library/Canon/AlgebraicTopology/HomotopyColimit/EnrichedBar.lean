import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.HomotopyColimit.BarFormula

universe w u v u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

variable {V : Type u₁} [Category.{v₁} V] {M : Type u₂} [Category.{v₂} M]
  {D : Type w} [SmallCategory D]

/-- The two-sided simplicial bar construction `B_•(G, D, F)`: `B_n = ∐_{d⃗ : [n] → D}
`T(G dₙ, F d₀)`; `θ : [m] → [n]` sends the summand `d⃗` to `θ ⋙ d⃗` by `G(d_{θ m} → dₙ)` and
`F(d₀ → d_{θ 0})`, so `d₀` uses `F`, `dₙ` uses `G` and inner faces compose.
Original citation: Riehl, Categorical Homotopy Theory, Definition 4.2.1.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.4; Blumberg–Mandell, Localization for THH(ku), arXiv:1111.4003, Definition 1.4.3.
Catalogue: ht-def-two-sided-bar-construction. -/
noncomputable def SimplicialObject.twoSidedBar [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M)
    (G : Dᵒᵖ ⥤ V) (F : D ⥤ M) : SimplicialObject M where
  obj n := ∐ fun d : ComposableArrows D n.unop.len ↦
    (G.prod F ⋙ Functor.uncurry.obj T).obj (op (d.obj (Fin.last _)), d.obj 0)
  map {n m} θ := Limits.Sigma.desc fun d ↦ (G.prod F ⋙ Functor.uncurry.obj T).map
      ((d.map (homOfLE (Fin.le_last _))).op, d.map (homOfLE (Fin.zero_le _))) ≫
    Limits.Sigma.ι (fun d' : ComposableArrows D m.unop.len ↦
      (G.prod F ⋙ Functor.uncurry.obj T).obj (op (d'.obj (Fin.last _)), d'.obj 0))
      (θ.unop.toOrderHom.monotone.functor ⋙ d)
  map_id n := Limits.Sigma.hom_ext _ _ fun d ↦ by
    dsimp only
    rw [Limits.Sigma.ι_desc, Category.comp_id]
    refine (congrArg (· ≫ _) ((congrArg _ (Prod.ext ?_ ?_)).trans (Functor.map_id _ _))).trans
      (Category.id_comp _)
    · exact congrArg Quiver.Hom.op ((congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _))
    · exact (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _)
  map_comp {n m k} θ θ' := Limits.Sigma.hom_ext _ _ fun d ↦ by
    dsimp only
    rw [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc,
      ← Category.assoc, ← Functor.map_comp]
    refine congrArg (· ≫ _) (congrArg _ (Prod.ext ?_ ?_))
    · exact congrArg Quiver.Hom.op
        ((congrArg d.map (Subsingleton.elim _ _)).trans (d.map_comp _ _))
    · exact (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_comp _ _)

/-- The cosimplicial cobar construction `C^•(G, D, F)`: `Cⁿ = ∏_{d⃗ : [n] → D} P(G d₀, F dₙ)`
(`P` the cotensor, contravariant in `G d₀`); `θ : [m] → [n]` projects to `θ ⋙ d⃗` and applies
`G(d₀ → d_{θ 0})` and `F(d_{θ m} → dₙ)`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 4.3.2.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.5.
Catalogue: ht-def-cobar-construction-cosimplicial. -/
noncomputable def CosimplicialObject.cobar [HasProducts.{w} M] (P : Vᵒᵖ ⥤ M ⥤ M)
    (G : D ⥤ V) (F : D ⥤ M) : CosimplicialObject M where
  obj n := ∏ᶜ fun d : ComposableArrows D n.len ↦
    (G.op.prod F ⋙ Functor.uncurry.obj P).obj (op (d.obj 0), d.obj (Fin.last _))
  map {m n} θ := Limits.Pi.lift fun d ↦ Limits.Pi.π (fun d' : ComposableArrows D m.len ↦
      (G.op.prod F ⋙ Functor.uncurry.obj P).obj (op (d'.obj 0), d'.obj (Fin.last _)))
      (θ.toOrderHom.monotone.functor ⋙ d) ≫ (G.op.prod F ⋙ Functor.uncurry.obj P).map
      ((d.map (homOfLE (Fin.zero_le _))).op, d.map (homOfLE (Fin.le_last _)))
  map_id n := Limits.Pi.hom_ext _ _ fun d ↦ by
    dsimp only
    rw [Limits.Pi.lift_π, Category.id_comp]
    refine (congrArg (_ ≫ ·) ((congrArg _ (Prod.ext ?_ ?_)).trans (Functor.map_id _ _))).trans
      (Category.comp_id _)
    · exact congrArg Quiver.Hom.op ((congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _))
    · exact (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _)
  map_comp {m n k} θ θ' := Limits.Pi.hom_ext _ _ fun d ↦ by
    dsimp only
    rw [Limits.Pi.lift_π, Category.assoc, Limits.Pi.lift_π, ← Category.assoc, Limits.Pi.lift_π,
      Category.assoc, ← Functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg _ (Prod.ext ?_ ?_))
    · exact congrArg Quiver.Hom.op
        ((congrArg d.map (Subsingleton.elim _ _)).trans (d.map_comp _ _))
    · exact (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_comp _ _)

/-- The realization `Δ' ⊗_{Δᵒᵖ} B_•(G, D, F)`, the coend `∫^n T(Δ'ⁿ, B_n)` of the simplicial bar
construction against a cosimplicial object `Δ'` of `V`, which is a parameter: the standard
`B(G, D, F)` is `barConstruction`, this coend at `V = sSet` and `Δ' = SSet.stdSimplex`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 4.2.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 12.3; Shulman, All (∞,1)-toposes have strict univalent universes, arXiv:1904.07004
(auxiliary; the standard notion is `barConstruction`, the weight `Δ'` fixed to the Yoneda embedding
`Δ ⥤ sSet`).
Catalogue: ht-def-two-sided-bar-construction. -/
noncomputable def SimplicialObject.twoSidedBarRealization [HasCoproducts.{w} M]
    (T : V ⥤ M ⥤ M) (Δ' : CosimplicialObject V) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙
      (Functor.whiskeringLeft SimplexCategory V M).obj Δ')] : M :=
  coend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj Δ')

/-- The weighted totalization `{Δ', C^•(G, D, F)}_Δ`, the end `∫_n P(Δ'ⁿ, Cⁿ)`, against a
cosimplicial object `Δ'` of `V`, which is a parameter: the standard `C(G, D, F)` is
`cobarConstruction`, the end against the Yoneda embedding `Δ ⥤ sSet`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 4.3.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.6; Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition
7.33; Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871 (auxiliary; the
standard notion is `cobarConstruction`, the weight fixed to the Yoneda embedding `Δ ⥤ sSet`).
Catalogue: ht-def-cobar-construction. -/
noncomputable def CosimplicialObject.totalCobar [HasProducts.{w} M] (P : Vᵒᵖ ⥤ M ⥤ M)
    (Δ' : CosimplicialObject V) (G : D ⥤ V) (F : D ⥤ M)
    [HasEnd (Δ'.op ⋙ P ⋙ (Functor.whiskeringLeft SimplexCategory M M).obj (cobar P G F))] : M :=
  end_ (Δ'.op ⋙ P ⋙ (Functor.whiskeringLeft SimplexCategory M M).obj (cobar P G F))

/-- The two-sided bar construction `B(G, D, F) = |B_•(G, D, F)| = Δ• ⊗_{Δᵒᵖ} B_•(G, D, F)`, the
coend `∫^n T(Δⁿ, B_n)` against the Yoneda embedding `Δ• = SSet.stdSimplex : Δ ⥤ sSet`, for
`G : Dᵒᵖ ⥤ sSet`. The tensor `T : sSet ⥤ M ⥤ M` is a bifunctor parameter. Not claimed: that `T` is
a tensoring of `M` over `sSet`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 4.2.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.6 (also Definition 12.3); Blumberg–Mandell, Localization for THH(ku), arXiv:1111.4003,
Definition 1.4.3; Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047.
Catalogue: ht-def-two-sided-bar-construction. -/
noncomputable def SimplicialObject.barConstruction [HasCoproducts.{w} M] (T : SSet.{v} ⥤ M ⥤ M)
    (G : Dᵒᵖ ⥤ SSet.{v}) (F : D ⥤ M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙
      (Functor.whiskeringLeft SimplexCategory SSet.{v} M).obj SSet.stdSimplex)] : M :=
  twoSidedBarRealization T SSet.stdSimplex G F

/-- The cobar construction `C(G, D, F) = {Δ•, C^•(G, D, F)}_Δ`, the end `∫_n Q(Δⁿ, Cⁿ)` against
the Yoneda embedding `Δ• = SSet.stdSimplex : Δ ⥤ sSet`: the levels `Cⁿ` use the cotensor
`P : Vᵒᵖ ⥤ M ⥤ M` over `V`, the totalization the cotensor `Q : sSetᵒᵖ ⥤ M ⥤ M` over `sSet`; both
are bifunctor parameters. Not claimed: that `P` and `Q` are cotensorings of `M`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 4.3.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.6.
Catalogue: ht-def-cobar-construction. -/
noncomputable def CosimplicialObject.cobarConstruction [HasProducts.{w} M] (P : Vᵒᵖ ⥤ M ⥤ M)
    (Q : SSet.{v}ᵒᵖ ⥤ M ⥤ M) (G : D ⥤ V) (F : D ⥤ M)
    [HasEnd (SSet.stdSimplex.op ⋙ Q ⋙
      (Functor.whiskeringLeft SimplexCategory M M).obj (cobar P G F))] : M :=
  end_ (SSet.stdSimplex.op ⋙ Q ⋙ (Functor.whiskeringLeft SimplexCategory M M).obj (cobar P G F))

end CategoryTheory

namespace TopCat

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The simplicial space `E_•(G)`, homogeneous model: `E_n = G^{n+1}`, `dᵢ` deletes and `sᵢ`
repeats the `i`-th coordinate (`θ^* g = g ∘ θ`); `G` acts on the right diagonally. For a
topological group `G` and with the product topology on the levels it is isomorphic to
May's form with e after g_i. This model differs from the printed one; the comparison with May's
printed faces and degeneracies is `groupE_iso_printed`.
See more: May, A concise course in algebraic topology, §16.5.
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
def groupE : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → G)
  map θ := TopCat.ofHom ⟨fun g ↦ g ∘ θ.unop.toOrderHom, continuous_pi fun _ ↦ continuous_apply _⟩

/-- `B_•(G) = E_•(G)/G`, levelwise the orbit space of the right diagonal action of `G`.
See more: May, A concise course in algebraic topology, §16.5, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.1.6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§A.2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.7.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 16, §5; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
def groupB : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (n.unop.len + 1) → G))
  map θ := TopCat.ofHom ⟨Quotient.map' (fun g ↦ g ∘ θ.unop.toOrderHom) fun _ _ ⟨a, h⟩ ↦
      ⟨a, congrArg (· ∘ θ.unop.toOrderHom) h⟩,
    (continuous_pi fun _ ↦ continuous_apply _).quotient_map' _⟩
  map_id _ := TopCat.ext fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl

/-- The quotient map `p_• : E_•(G) ⟶ B_•(G)`.
See more: May, A concise course in algebraic topology, §16.5, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.1.6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§A.2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.7.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 16, §5; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
def groupEProj : groupE G ⟶ groupB G where
  app _ := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The universal space `EG = |E_•(G)|`.
See more: May, A concise course in algebraic topology, §16.5, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.1.6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§A.2, prose; Sossinsky, Topology-2; Rognes, Spectral Sequences.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.7.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 16, §5; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
noncomputable def universalSpace : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj (groupE G)

/-- The classifying space `BG = |B_•(G)|`.
See more: May, A concise course in algebraic topology, §16.5, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.1.6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§A.2, prose; Sossinsky, Topology-2; Rognes, Spectral Sequences.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.7.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 16, §5; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
noncomputable def classifyingSpace : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj (groupB G)

/-- The projection `p = |p_•| : EG ⟶ BG`.
See more: May, A concise course in algebraic topology, §16.5, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.1.6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§A.2, prose; Sossinsky, Topology-2; Rognes, Spectral Sequences.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.7.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 16, §5; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-classifying-space-bg-and-universal-bundle-eg-of-a-topologica. -/
noncomputable def universalSpaceProj : universalSpace G ⟶ classifyingSpace G :=
  SimplicialObject.geometricRealization.map (groupEProj G)

end TopCat
