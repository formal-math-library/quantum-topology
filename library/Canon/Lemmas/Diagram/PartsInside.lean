/-
Parts with six ends have large parts inside.
-/
import Canon.Lemmas.Diagram.BetweenData
import Canon.Lemmas.Diagram.Boxes
import Canon.Lemmas.Diagram.Explorations
import Canon.Lemmas.Diagram.TenCrossings

/-!
# Parts inside a part with six ends

Let a part of a prime diagram have six ends and at most eleven crossings.  Then some part strictly
inside it has at most six ends, too, and at most seven crossings are left.  If the part has nine
crossings, then two neighbours are enough.  Among ten crossings one finds a triangle or two
neighbours with two arcs between them.  For eleven crossings a part with four of them is needed; it
is found by an exploration.

## Main results

* `RefinedNotions.exists_ssubset_of_numOut_eq_six`: the part inside.
* `RefinedNotions.exists_largest_ssubset`: a largest part inside a part that cannot lose a crossing.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- Among `N` crossings, out of which six arcs lead, the parts strictly inside with at most six ends
have at most `m` crossings.  Then no part has `w` crossings and at most `e` ends. -/
def isTooLarge (N m w e : ℕ) : Bool :=
  bif Nat.beq w 0 then false else
    bif Nat.ble N w then Nat.ble e 5 || Nat.ble (N + 1) w else
      Nat.ble e 2 || (Nat.ble (m + 1) w && Nat.ble e 6)

/-- Explorations of parts with nine, ten and eleven crossings. -/
def insideWalks : List ℕ := [
    joinNumbers [
      0x20004800120002800060001800c00030000a000240009000220008400210008000600004608c118230460801,
      0x28000600008000200048001200028000600018000200088002200048000a00028000600008004200108002,
      0x80008000200008000600018000200008000a0],
    joinNumbers [
      0xc10620c1e0c041e04041604041e0004038002600038001c00038007ff140480841082104608c118230460801,
      0x83c020f0102070081c04081c02030102038080c04080e02030102010080404098404038000e0011c00c10400,
      0x79e01030040c04060c01030040404058401210040404070401600040404038000800038001c00038000e000,
      0xc00810100e10028400810100e10100400020000e00043e010f8043e04043e010f8043e04041c01070041c04,
      0x10000f00300f0002c000900300d80026000900300870020c00830020c04020e00830020400810100c3002,
      0x14000500300588016000480300438010c00410010400410100438010c004101004100104004101006181002,
      0x8000200088002200048000a00028000600008004200108002200048001200028000600018008000708300500,
      0x80008000200008000600018000200008000a0002800060000800020004800120002800060001],
    joinNumbers [
      0x63804ffe220841001003ffc1411e20021e10021e1002080007ff808210420a01402104608c118230460801,
      0x20248c2024cc00212700ba00163013ff878a317ff000462e100b84041860241860259e70240c30248c20218e,
      0x4005ffc0010800801ffe0a08b8f862fe0426be199f81098f85ffc0811800801630048c46d86026d82026c8,
      0x198027ff01153ff80129ffc0057ef2027ef00246900272f902000813ff841a9ffc00110e113ff80023187081,
      0xc00108a010007ff810a00400e600108600108708108708001000868001a23480123480103480f0fe04988404,
      0x400084ffe022a99e81231801298c01138209ffc0450844342ffe04084221a04421a2b7981297d81000409ff,
      0xbff83821008003a08100401188681088205ffc00118b41040e102278010080094cf4084c604ffe006a7ff00,
      0x10388090384094be40948e00918c00948640858604ffe020841000403ffc08512f30b410084bdc2f000216f3,
      0xc200c3c200c3c100c00101486052182b78012b58012b18012318012b0c010f0803c1027ff0004208b4102d04,
      0x8c00a30020e30038400838600e1803c400f10038480e1203a400e90038c00e30038401e10260840800040003,
      0x200019ff80020146361002002100100239e0b8f8e2fe04263e27ff01046371f0211df0573c2ffe0a08c4043,
      0x221070841808a79c21060220020800808a388081b0026801043809841809841809841809830809830808a38,
      0x459ff8012cffc001000219ff8102800404a9840429c033ff0405c28c69800400460ce001a4006900841c2106,
      0x41061011779849800414e00718029001b4002d20208381208381000102b04243f8104bb8821c04020e33ff00,
      0x617ff0504618a11c40471010779811c00419c0047001001001c600518854700c56ee1083011a610690404498,
      0x46004c46004543010000cffc00108a31a820100108002012f30579c70ff0211e713ff808231af381097b82de,
      0x80382041c21070011070841600455f2107001101004040045470040e201380081c404c1c004c1c004c1c004c,
      0xe20200e119ff8022cffc00967fe00080100cffc081402002563002161819ff8202f1463610020023070c00e0,
      0x8d8c03620022630088c008bcf4261002091c0343016000dc001704103840903840800801690121fc0823f440,
      0x901c24074801d20071801c60070003c200011838600e08060e18028601800200d0c02434290e0629fd083800,
      0xc20238a00238a0023860023800020e300d8c00818c43bfe2c08010821010000800070c01c30078801e20070,
      0x8630810c20210c30430808630810c20218c00628008638018a00218000208000184026190620080638c2023,
      0x1070241070261e70240020260e20220e116ff800210718077fc10100301438c00e300471811c60211c204708,
      0x218e0062800838c00800020001e10038c021860221860220e20220c30220e1022080020e9010438083a404,
      0x8e0159fc085bf440e20200e11aff8012d7fc0010e301aff8202b04443018438810c20218c20438008638010e,
      0x631038c01e180611e70479c084434310e06177d0b8c0298002173d03c4008001038808643040e1024080020,
      0x2004206100386418261809820260808238808c20220808230c08a20220808238408c2022080819c00ae002,
      0x20250c20258c20228e00c28073fe020ace7813883013083013881012c61013821011c600718010000e7fc001,
      0x418c41821060231060841808c41831020230c20a30808c30830420218e0040002000098c051060251060258c,
      0x81ac006b00441c11060440808441c11060440808670811060401808400810020400808630c08230018e0098c,
      0x61809860261808261808c20230808230c08c20220808230808c20210808230008c0022080822000880022000,
      0x258820236f30dbc00e30038c05bfe1408420001dff010480bc10630010c00818c40630010c0080080063102,
      0x6f31443008c418310616ff8582118610118610821c046df220838128830120010118610b7fc1014906027ff2,
      0x880006bfe020801110602100204008085bcc081b801000095fc08843808843808841c08c41808c308657f023,
      0x1060211860ae001855dc310e0211070800029801002009c73c0886106bfe004b5ff001551fc09843009c4180,
      0x2020ef30230808820208c3023080842020ac202308088202067001ac0008006a40181ac011070441808441c1,
      0x103018138804e20138808138804e00138008138404e001280081ac004e0012800818c40e3806098602418090,
      0x20220e10230e002373d193fc08d8f450c20230e00c3805bfe160846460046c300420001dff010480b8106180,
      0x70c06c1018187010e10438008438410b00216f90438008408010200216380206190400024ff0220e20220e,
      0xe002a63f81311801330c0110000e7fc04120270423080806060b30028c00830020b3002c4009200207180040,
      0x450010461831c40c19be04c300e1819c003072f84c70040c32100006300201001339e8111880e7fc00973f,
      0x451c00f0803c202dff0c0422020022e30020e180eff8182104008c0c32030c008300c0e18078f8304f0011c,
      0x808400060e202010d066005bfe04490708b7fc04158c002100016ff809ab7fc001000816ff810aa18404b104,
      0xe0021e30058c00868c01630021e18020800078401e100386021e20220e20220e20220e10220e1020e181441,
      0x830020820020800820020e31020610020000e180479c11e70210e20438808438810e00210e1043800863801,
      0x4002000186408080608e20238808e20208e20228808a20208e10238008a00208e1022c008a0020eb002380,
      0x88080b8402e000a8002a00202e100ac002a000880080bc002b0008c00220020220008800220008400808c408,
      0x800420010402010d0200040004002190602f700bdc03e200f88080b8802e200b8802e20202e200a8802a200a,
      0x86004180102060139004e0011800460011802011900464011800420010802011900464010c00420080420010,
      0x200870021c00860020808020800820020800820200c30200400001001070601020040801020040818071801,
      0x1400030000c00400038418028000a00028000a00600b1002c400b00024018021c0087002180082002080082,
      0x400010002400090001400030000c000100044001100024000500014000300004002100084001100024000900,
      0x4000400010000400030000c00010000400050001400030000]]

/-- The explorations come to their ends. -/
theorem explore_insideWalks : ∀ q < 3, explore (isTooLarge (q + 9) (q + 1)) (q + 9) 60 1 [6] [] []
    [[0, 1, 2, 3, 4, 5]] (insideWalks.getD q 0) ≠ 0 := by
  decide +kernel

end Sketch

variable {D : PD} {O : Set D.Crossing}

/-- **A part inside.**  Let a part of a prime diagram have six ends and at most eleven crossings.
Then a part with at most six ends lies strictly inside it so that at most seven crossings are
left. -/
theorem exists_ssubset_of_numOut_eq_six (hD : D.IsPrime) (h6 : D.numOut O = 6) (h1 : 1 < O.ncard)
    (h11 : O.ncard ≤ 11) : ∃ X ⊂ O, X.Nonempty ∧ D.numOut X ≤ 6 ∧ O.ncard ≤ X.ncard + 7 := by
  by_contra! hcon
  have hO : O.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by lia)
  obtain ⟨x, hx, hx'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < D.numOut O by lia)
  have h9 : 9 ≤ O.ncard := by
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 h1
    have h2 := hcon {a} ⟨by simpa using ha, fun h => hab (h hb).symm⟩ (Set.singleton_nonempty a)
      (by rw [PD.numOut_singleton (hD.edge_fst_ne_self hab a)]; lia)
    rw [Set.ncard_singleton] at h2
    lia
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' h9
  have hOd := hD.isDiscPart_of_numOut_lt hO (by omega)
  have hSd := hOd.compl ⟨_, hx'⟩
  obtain ⟨l, hl⟩ := hD.exists_isRim hSd (by rwa [compl_compl])
  have hl6 : l.length = 6 := hl.length_eq.trans ((PD.numOut_compl O).trans h6)
  have h2 := Sketch.isDrawn_of_isRim hSd.inside hl (by lia) x
  rw [hl6] at h2
  refine h2.false_of_explore hD.1 (S := Oᶜ) (N := q + 9) (out := Sketch.isTooLarge (q + 9) (q + 1))
    (by rwa [compl_compl]) (fun X hX e he => ?_) rfl (Z := []) rfl
      (Sketch.explore_insideWalks q (by lia))
  have hXO : X ⊆ O := Set.disjoint_compl_right_iff_subset.1 hX
  have hbeq : ∀ a c : ℕ, Nat.beq a c = decide (a = c) := fun a c =>
    Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_eq])
  have hble : ∀ a c : ℕ, Nat.ble a c = decide (a ≤ c) := fun a c =>
    Bool.eq_iff_iff.2 (by rw [Nat.ble_eq, decide_eq_true_eq])
  have h3 := Set.ncard_le_ncard hXO (Set.toFinite _)
  have h4 : X.ncard = 0 ∨ 0 < X.ncard ∧ (X.ncard = q + 9 ∧ 6 ≤ e ∨
      X.ncard < q + 9 ∧ 4 ≤ e ∧ (6 < e ∨ X.ncard ≤ q + 1)) := by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (Set.ncard_empty _)
    refine Or.inr ⟨(Set.ncard_pos (Set.toFinite _)).2 hne, ?_⟩
    rcases hXO.eq_or_ssubset with rfl | hss
    · exact Or.inl ⟨hq, by lia⟩
    have h5 := Set.ncard_lt_ncard hss (Set.toFinite _)
    have h7 := hD.four_le_numOut hne ⟨_, fun h => hx' (hXO h)⟩
    refine Or.inr ⟨by omega, by lia, or_iff_not_imp_left.2 fun h8 => ?_⟩
    have := hcon X hss hne (by lia)
    omega
  simp only [Sketch.isTooLarge, hbeq, hble, Bool.cond_decide]
  split_ifs <;> simp <;> omega

/-- **A largest part inside.**  Let a part of a prime diagram have six ends and at most eleven
crossings, and let more than six arcs lead out of it as soon as one of its crossings is taken away.
Then a largest part with at most six ends that lies strictly inside it has six ends, and at most
seven crossings are left.  No part with at most six ends lies strictly between the two. -/
theorem exists_largest_ssubset (hD : D.IsPrime) (h6 : D.numOut O = 6) (h11 : O.ncard ≤ 11)
    (hO : ∀ c ∈ O, 6 < D.numOut (O \ {c})) :
    ∃ B ⊂ O, D.numOut B = 6 ∧ (Oᶜ ∪ B)ᶜ.ncard ≤ 7 ∧
      (∀ X ⊂ O, D.numOut X ≤ 6 → X.ncard ≤ B.ncard) ∧
      (∀ X, Oᶜ ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ) ∧
      ∀ X, B ⊂ X → Disjoint X Oᶜ → D.numOut X ≤ 6 → X = Oᶜᶜ := by
  obtain ⟨x, hx, hx'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < D.numOut O by lia)
  have h1 : 1 < O.ncard := by
    by_contra! h1
    have h2 := hO x.1 hx
    have h3 : O \ {x.1} = ∅ := Set.sdiff_eq_empty.2 fun y hy =>
      (Set.ncard_le_one (Set.toFinite _)).1 h1 y hy x.1 hx
    simp [h3, PD.numOut] at h2
  obtain ⟨X, hX, hX1, hX6, hX7⟩ := exists_ssubset_of_numOut_eq_six hD h6 h1 h11
  obtain ⟨B, ⟨hBO, hB6⟩, hB⟩ := Set.exists_max_image {X : Set D.Crossing | X ⊂ O ∧ D.numOut X ≤ 6}
    Set.ncard (Set.toFinite _) ⟨X, hX, hX6⟩
  have h2 := hB X ⟨hX, hX6⟩
  have h3 := (Set.ncard_pos (Set.toFinite _)).2 hX1
  have hBn : B.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
  have hB4 : D.numOut B ≠ 4 := fun h4 => by
    obtain ⟨d, hd, hdO, hdB⟩ := (hD.isDiscPart_of_numOut_lt ⟨_, hx⟩ (S := O) (by omega)).exists_arc
      hBO.1 hBn (Set.sdiff_nonempty.2 hBO.2)
    have h5 := PD.numOut_insert hdB (hD.edge_fst_ne_self (ne_of_mem_of_not_mem hd hdB) _)
    have h7 := PD.numTo_pos_iff.2 (⟨(D.edge d).2, by rwa [Prod.mk.eta, D.edge_edge]⟩ :
      ∃ i, (D.edge ((D.edge d).1, i)).1 ∈ B)
    rcases (Set.insert_subset hdO hBO.1).eq_or_ssubset with h8 | h8
    · have h9 := hO _ hdO
      rw [← h8, Set.insert_sdiff_self_of_notMem hdB] at h9
      lia
    · have h9 := hB _ ⟨h8, by lia⟩
      rw [Set.ncard_insert_of_notMem hdB] at h9
      lia
  refine ⟨B, hBO, ?_, ?_, fun X hX h6 => hB X ⟨hX, h6⟩, fun X hX hXB h6 => ?_,
    fun X hX hXO h6 => ?_⟩
  · obtain ⟨k, hk⟩ := D.even_numOut B
    have h5 := hD.four_le_numOut hBn ⟨_, fun h => hx' (hBO.1 h)⟩
    lia
  · have h5 := Set.ncard_sdiff_add_ncard_of_subset hBO.1
    rw [Set.compl_union, compl_compl, ← Set.sdiff_eq]
    lia
  · have h5 : Xᶜ ⊂ O :=
      ⟨Set.compl_subset_comm.1 hX.1, fun h => hX.2 (Set.subset_compl_comm.1 h)⟩
    have h7 := hB Xᶜ ⟨h5, by rwa [PD.numOut_compl]⟩
    rw [Set.eq_of_subset_of_ncard_le (Set.subset_compl_iff_disjoint_left.2 hXB) h7, compl_compl]
  · rw [compl_compl]
    by_contra hne
    exact (Set.ncard_lt_ncard hX (Set.toFinite _)).not_ge
      (hB X ⟨(Set.disjoint_compl_right_iff_subset.1 hXO).ssubset_of_ne hne, h6⟩)

end RefinedNotions
