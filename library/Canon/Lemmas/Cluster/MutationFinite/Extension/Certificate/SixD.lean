import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.SixC

/-!
# Certificate for weight 6, part 4

Windows that exclude a vertex of least weight 6, with the reasons for their successors, each
list checked by the kernel.
-/

namespace Cluster.Quiv.Certificate

/-- Lines 336 to 339 of the certificate for weight 6. -/
def lines6_36 : List Line := [
  ⟨6, 8749002899132047697490124700559722777608208005287360007183920904044672167709959703634450576605970704,
    1184272, 0, .between 1 5, [
      .part 10 5 261, .part 9 1 517, .part 9 1 517, .part 12 3 517, .part 10 5 49, .part 9 1 517,
      .part 9 1 517, .part 10 5 517, .part 3 6 773, .part 9 1 517, .part 9 1 517, .part 10 5 517,
      .part 3 6 773, .part 9 1 517, .part 9 1 517, .part 12 3 517, .part 10 5 49, .part 9 1 517,
      .part 9 1 517, .part 12 3 517, .part 10 5 49, .part 9 1 517, .part 9 1 517, .part 10 5 517,
      .part 3 6 773, .part 9 1 517, .part 9 1 517, .part 6 0 12321, .part 6 0 12321,
      .part 5 13 12306, .part 5 13 12306]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837520310544,
    17965584, 0, .between 1 5, [
      .part 10 5 261, .part 9 1 517, .part 9 1 517, .part 12 3 517, .part 9 1 517, .part 9 1 517,
      .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 9 1 517,
      .part 9 1 517, .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 9 1 517,
      .part 12 3 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 12 3 517,
      .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 9 1 517,
      .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 6 0 12321, .part 0 10 12321,
      .part 6 0 12321, .part 5 12 8961, .part 0 10 12321, .part 5 12 8961, .part 0 10 16402,
      .part 0 10 12306, .part 0 10 16402, .part 6 3 1029, .part 0 10 12306, .part 6 3 1029]⟩,
  ⟨6, 34175792574734561318436139387950156611091349729274687527646501728646383773964829137865138275090704,
    1184272, 0, .between 1 5, [
      .part 12 3 261, .part 9 1 517, .part 9 1 517, .part 12 3 517, .part 3 6 773, .part 9 1 517,
      .part 9 1 517, .part 10 5 517, .part 12 2 773, .part 9 1 517, .part 9 1 517, .part 10 5 517,
      .part 12 2 773, .part 9 1 517, .part 9 1 517, .part 12 3 517, .part 3 6 773, .part 9 1 517,
      .part 9 1 517, .part 12 3 517, .part 3 6 773, .part 9 1 517, .part 9 1 517, .part 10 5 517,
      .part 12 2 773, .part 9 1 517, .part 9 1 517, .part 6 0 16417, .part 6 0 16417,
      .part 6 3 1029, .part 6 3 1029]⟩,
  ⟨7, 41315998049390537434494740927840764723836611121406964155440578777770806402788366883845824896846357733793011916403241910544,
    17965584, 0, .between 1 5, [
      .part 12 3 261, .part 9 1 517, .part 9 1 517, .part 12 3 517, .part 9 1 517, .part 9 1 517,
      .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 9 1 517,
      .part 9 1 517, .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 9 1 517,
      .part 12 3 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 12 3 517,
      .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 9 1 517,
      .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 6 0 12321, .part 0 10 12321,
      .part 6 0 12321, .part 5 12 8961, .part 0 10 12321, .part 5 12 8961, .part 0 10 16402,
      .part 0 10 12306, .part 0 10 16402, .part 6 3 1029, .part 0 10 12306, .part 6 3 1029]⟩]

/-- The windows up to chunk 36 of the certificate for weight 6. -/
def known6_36 : List (List State) := known6_35 ++ [lines6_36.map Line.state]

/-- Chunk 36 of the certificate for weight 6 passes the check. -/
theorem check6_36 : chunkOK 6 parts known6_35 [] lines6_36 = true := by
  decide +kernel

/-- Lines 340 to 348 of the certificate for weight 6. -/
def lines6_37 : List Line := [
  ⟨6, 115792089237316195429848086744074588617105774088848230455559939452377166250256,
    2236960, 0, .between 1 5, [
      .part 9 1 261, .earlier 35 5 5517840 false, .earlier 35 6 5517840 false,
      .earlier 35 7 5517840 false, .earlier 36 0 5517840 false, .earlier 36 0 5456400 false,
      .earlier 36 1 106181136 false, .earlier 35 7 5517600 false, .earlier 36 2 5517840 false,
      .earlier 36 2 5456400 false, .earlier 36 3 106181136 false, .earlier 35 7 5517600 false,
      .earlier 36 2 5517840 false, .earlier 36 2 5456400 false, .earlier 36 3 106181136 false,
      .earlier 35 7 5517840 false, .earlier 36 0 5517840 false, .earlier 36 0 5456400 false,
      .earlier 36 1 106181136 false, .earlier 35 7 5517840 false, .earlier 36 0 5517840 false,
      .earlier 36 0 5456400 false, .earlier 36 1 106181136 false, .earlier 35 7 5517600 false,
      .earlier 36 2 5517840 false, .earlier 36 2 5456400 false, .earlier 36 3 106181136 false,
      .part 9 1 517, .part 3 6 773, .part 3 6 1029, .part 9 1 517, .part 3 6 773, .part 3 6 1029,
      .part 12 3 517, .part 12 3 261, .part 12 3 261, .part 10 5 517, .part 9 1 517, .part 9 1 517,
      .part 9 1 517, .part 12 3 517, .part 12 3 261, .part 12 3 261, .part 10 5 517, .part 9 1 517,
      .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 3 6 773, .part 3 6 1029, .part 9 1 517,
      .part 3 6 773, .part 3 6 1029, .part 10 5 517, .part 6 3 773, .part 6 3 1029, .part 12 3 517,
      .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 6 3 773, .part 6 3 1029,
      .part 12 3 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 6 0 12321,
      .part 6 0 16417, .part 6 0 12321, .part 6 1 17153, .part 6 0 16417, .part 6 1 17153,
      .part 3 6 773, .part 3 6 1029, .part 9 1 517, .part 3 6 1029, .part 9 1 517, .part 3 6 773,
      .part 9 1 517, .part 3 6 773, .part 3 6 1029, .part 3 6 773, .part 3 6 1029, .part 9 1 517,
      .part 3 6 1029, .part 9 1 517, .part 3 6 773, .part 9 1 517, .part 3 6 773, .part 3 6 1029,
      .part 6 3 773, .part 6 3 1029, .part 6 3 773, .part 6 3 1029, .part 6 3 1029, .part 6 3 1029,
      .part 3 6 773, .part 3 6 1029, .part 9 1 517, .part 3 6 1029, .part 9 1 517, .part 3 6 773,
      .part 9 1 517, .part 3 6 773, .part 3 6 1029, .part 3 6 773, .part 3 6 1029, .part 9 1 517,
      .part 3 6 1029, .part 9 1 517, .part 3 6 773, .part 9 1 517, .part 3 6 773, .part 3 6 1029,
      .part 6 3 773, .part 6 3 1029, .part 11 5 8961, .part 8 7 17153, .part 11 5 9217,
      .part 8 7 13313, .part 10 5 517, .part 6 3 773, .part 6 3 1029, .part 6 0 12306,
      .part 6 0 16402, .part 12 3 517, .part 12 3 261, .part 12 3 517, .part 12 3 261,
      .part 12 3 517, .part 12 3 261, .part 12 3 261, .part 12 3 517, .part 12 3 517,
      .part 12 3 517, .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 9 1 517,
      .part 9 1 517, .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 6 3 773,
      .part 6 3 1029, .part 11 5 8961, .part 8 7 17153, .part 11 5 9217, .part 8 7 13313,
      .part 10 5 517, .part 6 3 773, .part 6 3 1029, .part 6 0 12306, .part 6 0 16402,
      .part 12 3 517, .part 12 3 261, .part 12 3 517, .part 12 3 261, .part 12 3 517,
      .part 12 3 261, .part 12 3 261, .part 12 3 517, .part 12 3 517, .part 12 3 517,
      .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 10 5 517, .part 9 1 517, .part 9 1 517,
      .part 10 5 517, .part 9 1 517, .part 9 1 517, .part 9 1 517, .part 11 11 12306,
      .part 11 11 12306, .part 11 11 12321, .part 11 11 12321, .part 6 0 12321, .part 6 0 12321,
      .part 11 11 12306, .part 11 11 12306, .part 11 11 12321, .part 11 11 12321, .part 6 0 12321,
      .part 6 0 12321, .part 11 11 13313, .part 11 11 12306, .part 11 11 13313, .part 11 11 12321,
      .part 11 11 12306, .part 11 11 12321, .part 11 11 13313, .part 11 11 12306,
      .part 11 11 13313, .part 11 11 12321, .part 11 11 12306, .part 11 11 12321, .part 6 3 1029,
      .part 6 3 1029, .part 6 0 12306, .part 6 0 12306, .part 8 7 13314, .part 8 7 13314,
      .part 11 11 12321, .part 11 11 12321, .part 11 11 12306, .part 11 11 12306,
      .part 11 11 13313, .part 11 11 13313, .part 0 10 16402, .part 0 10 12306, .part 0 10 16402,
      .part 9 1 517, .part 0 10 12306, .part 9 1 517, .part 11 11 13314, .part 11 11 12321,
      .part 11 5 8961, .part 11 11 12306, .part 11 11 13314, .part 6 0 12306, .part 3 6 1029,
      .part 3 6 1029, .part 6 0 12306, .part 5 11 9024, .part 0 10 12306, .part 5 11 9264,
      .part 11 11 13314, .part 11 11 12321, .part 11 5 8961, .part 11 11 12306, .part 11 11 13314,
      .part 6 0 12306, .part 3 6 1029, .part 3 6 1029, .part 6 0 12306, .part 5 11 9024,
      .part 0 10 12306, .part 5 11 9264, .part 6 3 1029, .part 6 3 1029, .part 6 0 12306,
      .part 6 0 12306, .part 8 7 13314, .part 8 7 13314, .part 11 11 12321, .part 11 11 12321,
      .part 11 11 12306, .part 11 11 12306, .part 11 11 13313, .part 11 11 13313, .part 0 10 16402,
      .part 0 10 12306, .part 0 10 16402, .part 9 1 517, .part 0 10 12306, .part 9 1 517,
      .part 11 11 13314, .part 11 11 12321, .part 11 5 8961, .part 11 11 12306, .part 11 11 13314,
      .part 6 0 12306, .part 3 6 1029, .part 3 6 1029, .part 6 0 12306, .part 5 11 9024,
      .part 0 10 12306, .part 5 11 9264, .part 11 11 13314, .part 11 11 12321, .part 11 5 8961,
      .part 11 11 12306, .part 11 11 13314, .part 6 0 12306, .part 3 6 1029, .part 3 6 1029,
      .part 6 0 12306, .part 5 11 9024, .part 0 10 12306, .part 5 11 9264, .part 6 0 12321,
      .part 8 7 13313, .part 6 0 12321, .part 11 5 8961, .part 8 7 13313, .part 11 5 8961,
      .part 11 11 12306, .part 6 0 12306, .part 11 11 12321, .part 11 11 13314, .part 11 11 13314,
      .part 11 5 8961, .part 0 10 16417, .part 0 10 12321, .part 11 5 8961, .part 5 12 8961,
      .part 2 2 13314, .part 5 11 9264, .part 11 11 12306, .part 6 0 12306, .part 11 11 12321,
      .part 11 11 13314, .part 11 11 13314, .part 11 5 8961, .part 0 10 16417, .part 0 10 12321,
      .part 11 5 8961, .part 5 12 8961, .part 2 2 13314, .part 5 11 9264, .part 11 11 12306,
      .part 11 11 12306, .part 11 11 12321, .part 11 11 12321, .part 6 0 12321, .part 6 0 12321,
      .part 6 0 12321, .part 0 10 12321, .part 6 0 12321, .part 5 12 8961, .part 0 10 12321,
      .part 5 12 8961, .part 6 0 12321, .part 8 7 13313, .part 6 0 12321, .part 11 5 8961,
      .part 8 7 13313, .part 11 5 8961, .part 11 11 12306, .part 6 0 12306, .part 11 11 12321,
      .part 11 11 13314, .part 11 11 13314, .part 11 5 8961, .part 0 10 16417, .part 0 10 12321,
      .part 11 5 8961, .part 5 12 8961, .part 2 2 13314, .part 5 11 9264, .part 11 11 12306,
      .part 6 0 12306, .part 11 11 12321, .part 11 11 13314, .part 11 11 13314, .part 11 5 8961,
      .part 0 10 16417, .part 0 10 12321, .part 11 5 8961, .part 5 12 8961, .part 2 2 13314,
      .part 5 11 9264, .part 11 11 12306, .part 11 11 12306, .part 11 11 12321, .part 11 11 12321,
      .part 6 0 12321, .part 6 0 12321, .part 6 0 12321, .part 0 10 12321, .part 6 0 12321,
      .part 5 12 8961, .part 0 10 12321, .part 5 12 8961]⟩,
  ⟨5, 115792089237316195429848086744074588617105774088848230455559939452377164153104,
    139808, 0, .neighbour, [
      .earlier 32 0 4411920 false, .earlier 32 0 2184240 true, .earlier 37 0 5517840 false,
      .earlier 37 0 5379120 true]⟩,
  ⟨5, 6277101735386680763835789423207666416102355444464034644240,
    139808, 0, .neighbour, [
      .earlier 33 0 4411920 false, .earlier 37 0 4534800 false]⟩,
  ⟨5, 231584178474632390853419071752762496470375758754488794495017523460290293793040,
    139808, 0, .neighbour, [
      .earlier 35 0 4411920 false, .earlier 37 0 4330800 true]⟩,
  ⟨4, 6277101735386680763835789423207666416102355444464034513168,
    8736, 0, .neighbour, [
      .earlier 35 1 213520 false, .earlier 37 1 274960 false, .earlier 37 2 274960 false,
      .earlier 37 3 274960 false]⟩,
  ⟨5, 75557863725914323558672,
    135696, 0, .between 1 3, [
      .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 100433627766186892221372630771322662657637687111424552345872,
    135696, 0, .between 1 3, [
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 1606938044258990275547406610211897618013174851227615450243344,
    135440, 0, .between 1 3, [
      .part 10 5 259, .part 12 3 515, .part 12 3 515, .part 6 3 33, .part 12 3 515, .part 12 3 515,
      .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 9 1 515, .part 12 3 515, .part 12 3 515,
      .part 6 3 33, .part 12 3 515, .part 12 3 515, .part 6 3 33, .part 12 3 515, .part 12 3 515,
      .part 9 1 515, .part 12 3 515, .part 12 3 515]⟩,
  ⟨5, 1852673427797059538153275090440517064394615393987875270390845616247490234949904,
    70160, 0, .between 1 3, [
      .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515]⟩]

/-- The windows up to chunk 37 of the certificate for weight 6. -/
def known6_37 : List (List State) := known6_36 ++ [lines6_37.map Line.state]

/-- Chunk 37 of the certificate for weight 6 passes the check. -/
theorem check6_37 : chunkOK 6 parts known6_36 [] lines6_37 = true := by
  decide +kernel

/-- Lines 349 to 360 of the certificate for weight 6. -/
def lines6_38 : List Line := [
  ⟨6, 34175792574734561318320347298712840415661501642530612939029395954557535543509269198412761108979984,
    1184272, 0, .between 1 3, [
      .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨6, 8749002899132047697490008908470485461412778157200615932595303798270583319479504143694998199439859984,
    1184272, 0, .between 1 3, [
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 139536,
    139808, 0, .between 1 3, [
      .part 9 1 259, .earlier 37 5 274960 false, .earlier 37 6 274960 false,
      .earlier 37 7 274960 false, .earlier 37 8 274960 false, .earlier 38 0 5517840 false,
      .earlier 37 7 274720 false, .earlier 37 8 213520 false, .earlier 38 1 5517840 false,
      .earlier 37 7 274720 false, .earlier 37 8 213520 false, .earlier 38 1 5517840 false,
      .earlier 37 7 274960 false, .earlier 37 8 274960 false, .earlier 38 0 5517840 false,
      .earlier 37 7 274960 false, .earlier 37 8 274960 false, .earlier 38 0 5517840 false,
      .earlier 37 7 274720 false, .earlier 37 8 213520 false, .earlier 38 1 5517840 false,
      .part 9 1 515, .part 10 5 259, .part 9 1 515, .part 10 5 259, .part 12 3 515, .part 9 1 516,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 516, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 259, .part 9 1 515, .part 12 3 259,
      .part 10 5 515, .part 9 1 516, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 516, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 9 1 516, .part 9 1 516,
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 259, .part 12 3 259, .part 9 1 515,
      .part 9 1 515, .part 12 3 259, .part 9 1 516, .part 9 1 516, .part 10 5 259, .part 9 1 515,
      .part 9 1 515, .part 10 5 259, .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 10 5 259,
      .part 10 5 516, .part 10 5 515, .part 10 5 515, .part 9 1 516, .part 12 3 516,
      .part 12 3 515, .part 12 3 515, .part 9 1 516, .part 12 3 515, .part 12 3 515,
      .part 10 5 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 516,
      .part 10 5 515, .part 10 5 515, .part 9 1 516, .part 12 3 516, .part 12 3 515,
      .part 12 3 515, .part 9 1 516, .part 12 3 515, .part 12 3 515, .part 10 5 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515,
      .part 12 3 515, .part 10 5 515, .part 10 5 515, .part 9 1 515, .part 12 3 515, .part 9 1 515,
      .part 12 3 515, .part 10 5 515, .part 10 5 515]⟩,
  ⟨5, 231584178474632390847141970017375815706539969331281128154473031741740582707472,
    135696, 0, .between 1 3, [
      .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 231584178474632390947575597783562707927912600102603790736552855127250811494672,
    135696, 0, .between 1 3, [
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 231584178474632392454080014276366091253946579543178746092090019243441709392144,
    135440, 0, .between 1 3, [
      .part 10 5 259, .part 12 3 515, .part 12 3 515, .part 6 3 33, .part 12 3 515, .part 12 3 515,
      .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 9 1 515, .part 12 3 515, .part 12 3 515,
      .part 6 3 33, .part 12 3 515, .part 12 3 515, .part 6 3 33, .part 12 3 515, .part 12 3 515,
      .part 9 1 515, .part 12 3 515, .part 12 3 515]⟩,
  ⟨5, 2084257606271691929000417060457892880101155363319156398469760784263316494098704,
    70160, 0, .between 1 3, [
      .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515]⟩,
  ⟨6, 34175792574734561318551931477187472806508643612547988754735935923888816671588184366428587368128784,
    1184272, 0, .between 1 3, [
      .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 474515981694521768845894330193369233274921769790566354097563742771154058991378704,
    70160, 0, .between 1 3, [
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515]⟩,
  ⟨6, 8749002899132047697490240492648960093803625299170633308411010338239914600607583058863014025699008784,
    1184272, 0, .between 1 3, [
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515,
      .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 12 3 515, .part 10 5 515,
      .part 10 5 515]⟩,
  ⟨5, 231584178474632390847141970017375815706539969331281128078915168015826259288336,
    139808, 0, .between 1 3, [
      .part 9 1 259, .earlier 38 3 274960 false, .earlier 38 4 274960 false,
      .earlier 38 5 274960 false, .earlier 38 6 274960 false, .earlier 38 7 5517840 false,
      .earlier 38 5 274720 false, .earlier 38 8 274960 false, .earlier 38 9 5517840 false,
      .earlier 38 5 274720 false, .earlier 38 8 274960 false, .earlier 38 9 5517840 false,
      .earlier 38 5 274960 false, .earlier 38 6 274960 false, .earlier 38 7 5517840 false,
      .earlier 38 5 274960 false, .earlier 38 6 274960 false, .earlier 38 7 5517840 false,
      .earlier 38 5 274720 false, .earlier 38 8 274960 false, .earlier 38 9 5517840 false,
      .part 9 1 515, .part 10 5 259, .part 9 1 515, .part 10 5 259, .part 12 3 515, .part 9 3 576,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 12 3 515, .part 9 3 576, .part 10 5 515,
      .part 9 1 515, .part 9 1 515, .part 9 1 515, .part 12 3 259, .part 9 1 515, .part 12 3 259,
      .part 10 5 515, .part 9 3 576, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 10 5 515,
      .part 9 3 576, .part 12 3 515, .part 9 1 515, .part 9 1 515, .part 9 3 576, .part 9 3 576,
      .part 12 3 259, .part 9 1 515, .part 9 1 515, .part 12 3 259, .part 12 3 259, .part 9 1 515,
      .part 9 1 515, .part 12 3 259, .part 9 3 576, .part 9 3 576, .part 10 5 259, .part 9 1 515,
      .part 9 1 515, .part 10 5 259, .part 10 5 259, .part 9 1 515, .part 9 1 515, .part 10 5 259,
      .part 9 3 320, .part 10 5 515, .part 10 5 515, .part 9 3 576, .part 12 3 576, .part 12 3 515,
      .part 12 3 515, .part 9 3 576, .part 12 3 515, .part 12 3 515, .part 10 5 515, .part 9 1 515,
      .part 10 5 515, .part 9 1 515, .part 9 1 515, .part 9 3 320, .part 10 5 515, .part 10 5 515,
      .part 9 3 576, .part 12 3 576, .part 12 3 515, .part 12 3 515, .part 9 3 576, .part 12 3 515,
      .part 12 3 515, .part 10 5 515, .part 9 1 515, .part 10 5 515, .part 9 1 515, .part 9 1 515,
      .part 12 3 515, .part 12 3 515, .part 10 5 515, .part 9 1 515, .part 10 5 515, .part 9 1 515,
      .part 12 3 515, .part 12 3 515, .part 10 5 515, .part 9 1 515, .part 10 5 515, .part 9 1 515,
      .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 12 3 515, .part 10 5 515, .part 10 5 515,
      .part 9 1 515, .part 12 3 515, .part 9 1 515, .part 12 3 515, .part 10 5 515, .part 10 5 515]⟩,
  ⟨4, 8464,
    8736, 0, .neighbour, [
      .earlier 35 2 213520 false, .earlier 37 2 213520 false, .earlier 38 2 274960 false,
      .earlier 38 10 274960 false]⟩]

/-- The windows up to chunk 38 of the certificate for weight 6. -/
def known6_38 : List (List State) := known6_37 ++ [lines6_38.map Line.state]

/-- Chunk 38 of the certificate for weight 6 passes the check. -/
theorem check6_38 : chunkOK 6 parts known6_37 [] lines6_38 = true := by
  decide +kernel

/-- Lines 361 to 376 of the certificate for weight 6. -/
def lines6_39 : List Line := [
  ⟨5, 231584178474632390859696173488149177234211548177696460986677742630668651725072,
    135696, 0, .between 1 4, [
      .part 9 3 320, .small 0 1, .part 12 3 320, .small 0 1, .part 9 3 560, .small 0 1,
      .part 12 3 320, .part 9 3 560, .part 12 3 320, .part 12 3 320, .part 9 3 560, .part 12 3 320,
      .small 0 1, .part 9 3 560, .small 0 1, .small 0 1, .part 9 3 560, .small 0 1, .part 12 3 320,
      .part 9 3 560, .part 12 3 320, .part 9 3 560, .part 9 3 560, .part 9 3 560, .part 9 3 560,
      .part 12 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 304, .part 9 3 560,
      .part 9 3 304, .part 9 3 560]⟩,
  ⟨5, 231584178474632390960129801254336069455584178949019123568757566016178880512272,
    135696, 0, .between 1 3, [
      .part 12 3 304, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 560,
      .part 12 6 49, .part 9 3 560, .part 9 3 560, .part 12 6 49, .part 9 3 560, .part 9 3 560,
      .part 12 3 560, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 560,
      .part 12 6 49, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 12 3 560, .part 12 6 49,
      .part 12 6 49]⟩,
  ⟨5, 231584178474632392466634217747139452781618158389594078924294730132369778409744,
    135440, 0, .between 1 4, [
      .part 9 3 320, .small 0 1, .part 12 3 320, .part 6 3 33, .part 12 3 560, .small 0 1,
      .part 12 3 560, .part 12 3 560, .part 12 3 320, .part 12 3 560, .part 12 3 560,
      .part 12 3 320, .part 6 3 33, .part 12 3 560, .small 0 1, .part 6 3 33, .part 12 3 560,
      .small 0 1, .part 12 3 560, .part 12 3 560, .part 12 3 320]⟩,
  ⟨5, 2084257606271691929012971263928666241628826942165571731301965495152244563116304,
    70160, 0, .between 1 4, [
      .part 12 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 560, .part 9 3 576,
      .part 12 6 65, .part 9 3 560, .part 9 3 576, .part 12 6 65, .part 9 3 560, .part 9 3 576,
      .part 12 3 576, .part 9 3 560, .part 9 3 576, .part 12 3 576, .part 9 3 560, .part 9 3 576,
      .part 12 6 65, .part 9 3 560, .part 9 3 576]⟩,
  ⟨6, 34175792574734561318551931477187472806521197816018762116263607502735232004420389077317515437146384,
    1184272, 0, .between 3 5, [
      .part 9 1 1328, .part 12 7 1328, .part 9 3 560, .part 9 3 560, .part 12 7 1328,
      .part 12 7 1328, .part 12 7 1328, .part 9 3 560, .part 12 3 560, .part 9 3 560,
      .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 560, .part 9 3 560,
      .part 12 7 1328, .part 12 7 1328, .part 12 7 1328, .part 9 3 560, .part 12 7 1328,
      .part 12 7 1328, .part 12 7 1328, .part 9 3 560, .part 12 3 560, .part 9 3 560,
      .part 9 3 560, .part 12 2 1072, .part 12 2 1072, .part 12 3 560, .part 12 3 560]⟩,
  ⟨6, 8749002899132047697490240492648960093803637853374104081772538009818761015940415263573902953768026384,
    1184272, 0, .between 1 3, [
      .part 12 3 304, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 560,
      .part 9 3 560, .part 12 6 49, .part 9 3 560, .part 9 3 560, .part 9 3 560, .part 12 6 49,
      .part 9 3 560, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 560,
      .part 9 3 560, .part 12 3 560, .part 9 3 560, .part 9 3 560, .part 9 3 560, .part 12 6 49,
      .part 9 3 560, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 12 3 560, .part 12 6 49,
      .part 12 6 49]⟩,
  ⟨5, 231584178474632390859696173488149177234211548177696460911119878904754328305936,
    139808, 0, .between 1 3, [
      .part 9 3 304, .earlier 39 0 274960 false, .earlier 39 1 274960 false,
      .earlier 39 2 274960 false, .earlier 39 3 274960 false, .earlier 39 4 5517840 false,
      .earlier 39 2 274720 false, .earlier 39 3 213520 false, .earlier 39 5 5517840 false,
      .earlier 39 2 274720 false, .earlier 39 3 213520 false, .earlier 39 5 5517840 false,
      .earlier 39 2 274960 false, .earlier 39 3 274960 false, .earlier 39 4 5517840 false,
      .earlier 39 2 274960 false, .earlier 39 3 274960 false, .earlier 39 4 5517840 false,
      .earlier 39 2 274720 false, .earlier 39 3 213520 false, .earlier 39 5 5517840 false,
      .part 9 3 560, .part 11 4 1072, .part 9 3 560, .part 11 4 1072, .part 12 3 560,
      .part 9 3 576, .part 9 3 304, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 576,
      .part 9 3 304, .part 9 3 560, .part 9 3 560, .part 9 3 560, .part 12 3 304, .part 9 3 560,
      .part 12 3 304, .part 9 3 576, .part 9 3 576, .part 12 3 560, .part 9 3 560, .part 9 3 560,
      .part 9 3 576, .part 9 3 576, .part 12 3 560, .part 9 3 560, .part 9 3 560, .part 9 3 576,
      .part 9 3 576, .part 12 3 304, .part 9 3 560, .part 9 3 560, .part 12 3 304, .part 12 3 304,
      .part 9 3 560, .part 9 3 560, .part 12 3 304, .part 9 3 576, .part 9 3 576, .part 11 4 1072,
      .part 9 3 560, .part 9 3 560, .part 11 4 1072, .part 11 4 1072, .part 9 3 560, .part 9 3 560,
      .part 11 4 1072, .part 9 3 320, .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 12 3 576,
      .part 12 3 560, .part 12 3 560, .part 9 3 576, .part 12 3 560, .part 12 3 560, .part 9 3 304,
      .part 9 3 560, .part 9 3 304, .part 9 3 560, .part 9 3 560, .part 9 3 320, .part 12 3 576,
      .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 12 3 560, .part 12 3 560, .part 9 3 576,
      .part 12 3 560, .part 12 3 560, .part 9 3 304, .part 9 3 560, .part 9 3 304, .part 9 3 560,
      .part 9 3 560, .part 12 3 560, .part 12 3 560, .part 11 4 1072, .part 9 3 560,
      .part 11 4 1072, .part 9 3 560, .part 12 3 560, .part 12 3 560, .part 11 4 1072,
      .part 9 3 560, .part 11 4 1072, .part 9 3 560, .part 9 3 560, .part 12 3 560, .part 9 3 560,
      .part 12 3 560, .part 9 3 304, .part 9 3 304, .part 9 3 560, .part 12 3 560, .part 9 3 560,
      .part 12 3 560, .part 9 3 304, .part 9 3 304]⟩,
  ⟨4, 12554203470773361527671578846415332832204710888928069026064,
    8736, 0, .neighbour, [
      .earlier 35 3 213520 false, .earlier 37 3 213520 false, .earlier 38 10 213520 false,
      .earlier 39 6 274960 false]⟩,
  ⟨3, 272,
    544, 0, .neighbour, [
      .earlier 35 4 12816 false, .earlier 37 4 12816 false, .earlier 38 11 12816 false,
      .earlier 39 7 12816 false]⟩,
  ⟨5, 340282366920938539021238333346091769872,
    135696, 0, .between 1 3, [
      .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 12 2 19, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 12 2 19, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 100433627766186892221712913138243601121101061718856320557072,
    135696, 0, .between 1 3, [
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 9 1 259, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 1606938044258990275547746892578818556476638225835047218454544,
    135440, 0, .between 1 3, [
      .part 10 5 259, .part 12 2 19, .part 9 1 259, .part 10 5 33, .part 12 2 19, .part 12 2 19,
      .part 3 6 515, .part 9 1 259, .part 9 1 259, .part 3 6 515, .part 9 1 259, .part 9 1 259,
      .part 10 5 33, .part 12 2 19, .part 12 2 19, .part 10 5 33, .part 12 2 19, .part 12 2 19,
      .part 3 6 515, .part 9 1 259, .part 9 1 259]⟩,
  ⟨5, 1852673427797059538153275090440517064394955676354796208854308990854922003161104,
    70160, 0, .between 1 3, [
      .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 12 2 19, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515]⟩,
  ⟨6, 34175792574734561318320347298712840415661501642530612939029736236924456481972732573020192877191184,
    1184272, 0, .between 1 3, [
      .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 12 2 19, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 100433627766186893615509488046407547471805820242248559894544,
    135440, 0, .between 1 3, [
      .part 12 3 259, .part 6 3 515, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 6 3 515,
      .part 12 2 515, .part 6 3 515, .part 6 3 515, .part 12 2 515, .part 6 3 515, .part 6 3 515,
      .part 3 6 515, .part 6 3 515, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 6 3 515,
      .part 12 2 515, .part 6 3 515, .part 6 3 515]⟩,
  ⟨6, 8749002899132047697490008908470485461412778157200615932595304138552950240417967607069605631208071184,
    1184272, 0, .between 1 3, [
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 9 1 259, .part 6 3 515,
      .part 6 3 515]⟩]

/-- The windows up to chunk 39 of the certificate for weight 6. -/
def known6_39 : List (List State) := known6_38 ++ [lines6_39.map Line.state]

/-- Chunk 39 of the certificate for weight 6 passes the check. -/
theorem check6_39 : chunkOK 6 parts known6_38 [] lines6_39 = true := by
  decide +kernel

/-- Lines 377 to 396 of the certificate for weight 6. -/
def lines6_40 : List Line := [
  ⟨5, 340282366920938463463374607431768350736,
    139808, 0, .between 1 3, [
      .part 9 1 259, .earlier 39 9 274960 false, .earlier 39 10 274960 false,
      .earlier 39 11 274960 false, .earlier 39 12 274960 false, .earlier 39 13 5517840 false,
      .earlier 39 14 274960 false, .earlier 39 12 213520 false, .earlier 39 15 5517840 false,
      .earlier 39 14 274960 false, .earlier 39 12 213520 false, .earlier 39 15 5517840 false,
      .earlier 39 11 274960 false, .earlier 39 12 274960 false, .earlier 39 13 5517840 false,
      .earlier 39 11 274960 false, .earlier 39 12 274960 false, .earlier 39 13 5517840 false,
      .earlier 39 14 274960 false, .earlier 39 12 213520 false, .earlier 39 15 5517840 false,
      .part 3 6 515, .part 10 5 259, .part 3 6 515, .part 10 5 259, .part 12 3 259, .part 3 6 516,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 12 3 259, .part 3 6 516, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 12 3 259, .part 3 6 515, .part 12 3 259,
      .part 6 3 515, .part 3 6 516, .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 516, .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 3 6 516, .part 3 6 516,
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 12 3 259, .part 12 3 259, .part 3 6 515,
      .part 3 6 515, .part 12 3 259, .part 3 6 516, .part 3 6 516, .part 10 5 259, .part 3 6 515,
      .part 3 6 515, .part 10 5 259, .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 10 5 259,
      .part 6 3 516, .part 6 3 515, .part 6 3 515, .part 3 6 516, .part 9 1 260, .part 12 3 259,
      .part 12 3 259, .part 3 6 516, .part 9 1 259, .part 9 1 259, .part 6 3 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 516, .part 6 3 515, .part 6 3 515,
      .part 3 6 516, .part 9 1 260, .part 12 3 259, .part 12 3 259, .part 3 6 516, .part 9 1 259,
      .part 9 1 259, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 9 1 259, .part 9 1 259, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 3 6 515,
      .part 9 1 259, .part 9 1 259, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 3 6 515,
      .part 3 6 515, .part 12 3 259, .part 3 6 515, .part 12 3 259, .part 6 3 515, .part 6 3 515,
      .part 3 6 515, .part 12 3 259, .part 3 6 515, .part 12 3 259, .part 6 3 515, .part 6 3 515]⟩,
  ⟨5, 231584178474632390847141970017375815706880251698202066617936406349172350918672,
    135696, 0, .between 1 3, [
      .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 12 2 19, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 12 2 19, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 231584178474632390947575597783562707928252882469524729200016229734682579705872,
    135696, 0, .between 1 3, [
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 9 1 259, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 231584178474632392454080014276366091254286861910099684555553393850873477603344,
    135440, 0, .between 1 3, [
      .part 10 5 259, .part 12 2 19, .part 9 1 259, .part 10 5 33, .part 12 2 19, .part 12 2 19,
      .part 3 6 515, .part 9 1 259, .part 9 1 259, .part 3 6 515, .part 9 1 259, .part 9 1 259,
      .part 10 5 33, .part 12 2 19, .part 12 2 19, .part 10 5 33, .part 12 2 19, .part 12 2 19,
      .part 3 6 515, .part 9 1 259, .part 9 1 259]⟩,
  ⟨5, 2084257606271691929000417060457892880101495645686077336933224158870748262309904,
    70160, 0, .between 1 3, [
      .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 12 2 19, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515]⟩,
  ⟨6, 34175792574734561318551931477187472806508643612547988754736276206255737610051647741036019136339984,
    1184272, 0, .between 1 3, [
      .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 12 2 19, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 12 2 19, .part 12 2 19, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 231584178474632390947575597783562709322049457377688675550720988258074819043344,
    135440, 0, .between 1 3, [
      .part 12 3 259, .part 6 3 515, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 6 3 515,
      .part 12 2 515, .part 6 3 515, .part 6 3 515, .part 12 2 515, .part 6 3 515, .part 6 3 515,
      .part 3 6 515, .part 6 3 515, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 6 3 515,
      .part 12 2 515, .part 6 3 515, .part 6 3 515]⟩,
  ⟨5, 474515981694521768845894330193369233274922110072933275036027206145761490759589904,
    70160, 0, .between 1 3, [
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515]⟩,
  ⟨6, 8749002899132047697490240492648960093803625299170633308411010678522281521546046522237621457467219984,
    1184272, 0, .between 1 3, [
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515,
      .part 3 6 515, .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 9 1 259, .part 9 1 259, .part 6 3 515,
      .part 6 3 515]⟩,
  ⟨5, 231584178474632390847141970017375815706880251698202066542378542623258027499536,
    139808, 0, .between 1 3, [
      .part 9 1 259, .earlier 40 1 274960 false, .earlier 40 2 274960 false,
      .earlier 40 3 274960 false, .earlier 40 4 274960 false, .earlier 40 5 5517840 false,
      .earlier 40 6 274960 false, .earlier 40 7 274960 false, .earlier 40 8 5517840 false,
      .earlier 40 6 274960 false, .earlier 40 7 274960 false, .earlier 40 8 5517840 false,
      .earlier 40 3 274960 false, .earlier 40 4 274960 false, .earlier 40 5 5517840 false,
      .earlier 40 3 274960 false, .earlier 40 4 274960 false, .earlier 40 5 5517840 false,
      .earlier 40 6 274960 false, .earlier 40 7 274960 false, .earlier 40 8 5517840 false,
      .part 3 6 515, .part 10 5 259, .part 3 6 515, .part 10 5 259, .part 12 3 259, .part 5 0 576,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 12 3 259, .part 5 0 576, .part 6 3 515,
      .part 3 6 515, .part 3 6 515, .part 3 6 515, .part 12 3 259, .part 3 6 515, .part 12 3 259,
      .part 6 3 515, .part 5 0 576, .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 6 3 515,
      .part 5 0 576, .part 9 1 259, .part 3 6 515, .part 3 6 515, .part 5 0 576, .part 5 0 576,
      .part 12 3 259, .part 3 6 515, .part 3 6 515, .part 12 3 259, .part 12 3 259, .part 3 6 515,
      .part 3 6 515, .part 12 3 259, .part 5 0 576, .part 5 0 576, .part 10 5 259, .part 3 6 515,
      .part 3 6 515, .part 10 5 259, .part 10 5 259, .part 3 6 515, .part 3 6 515, .part 10 5 259,
      .part 6 3 576, .part 6 3 515, .part 6 3 515, .part 5 0 576, .part 10 5 576, .part 12 3 259,
      .part 12 3 259, .part 5 0 576, .part 9 1 259, .part 9 1 259, .part 6 3 515, .part 3 6 515,
      .part 6 3 515, .part 3 6 515, .part 3 6 515, .part 6 3 576, .part 6 3 515, .part 6 3 515,
      .part 5 0 576, .part 10 5 576, .part 12 3 259, .part 12 3 259, .part 5 0 576, .part 9 1 259,
      .part 9 1 259, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 3 6 515, .part 3 6 515,
      .part 9 1 259, .part 9 1 259, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 3 6 515,
      .part 9 1 259, .part 9 1 259, .part 6 3 515, .part 3 6 515, .part 6 3 515, .part 3 6 515,
      .part 3 6 515, .part 12 3 259, .part 3 6 515, .part 12 3 259, .part 6 3 515, .part 6 3 515,
      .part 3 6 515, .part 12 3 259, .part 3 6 515, .part 12 3 259, .part 6 3 515, .part 6 3 515]⟩,
  ⟨4, 340282366920938463463374607431768219664,
    8736, 0, .neighbour, [
      .earlier 37 2 205840 false, .earlier 37 3 201760 true, .earlier 40 0 274960 false,
      .earlier 40 9 274960 false]⟩,
  ⟨3, 340282366920938463463374607431768211472,
    544, 0, .neighbour, [
      .earlier 37 4 8976 false, .earlier 37 4 4896 true, .earlier 40 10 12816 false,
      .earlier 40 10 12576 true]⟩,
  ⟨4, 8720,
    8736, 0, .neighbour, [
      .earlier 38 2 205840 false, .earlier 40 0 205840 false]⟩,
  ⟨4, 12554203470773361527671578846415332832204710888928069026320,
    8736, 0, .neighbour, [
      .earlier 38 10 205840 false, .earlier 40 9 205840 false]⟩,
  ⟨3, 528,
    544, 0, .neighbour, [
      .earlier 38 11 8976 false, .earlier 40 10 8976 false, .earlier 40 12 12816 false,
      .earlier 40 13 12816 false]⟩,
  ⟨4, 12554203470773361528352143580257209759131460103791605448720,
    8736, 0, .neighbour, [
      .earlier 39 6 205840 false, .earlier 40 0 205120 true]⟩,
  ⟨3, 680564733841876926926749214863536422928,
    544, 0, .neighbour, [
      .earlier 39 7 8976 false, .earlier 40 10 8496 true, .earlier 40 13 8976 false,
      .earlier 40 15 12816 false]⟩,
  ⟨2, 16,
    32, 0, .neighbour, [
      .earlier 39 8 528 false, .earlier 40 11 528 false, .earlier 40 14 528 false,
      .earlier 40 16 528 false]⟩,
  ⟨4, 4722366482869645222432,
    8464, 0, .between 1 2, [
      .part 12 6 258, .part 12 12 18, .part 12 7 513, .part 12 12 18, .part 12 12 18,
      .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 12 18,
      .part 12 12 18, .part 12 12 18, .part 12 12 18, .part 12 7 513, .part 12 7 513]⟩,
  ⟨4, 100433627766186893615169205679486609008342445634816791552544,
    4368, 0, .between 1 2, [
      .part 12 6 258, .part 12 12 18, .part 12 7 513, .part 12 12 18, .part 12 12 18,
      .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 12 18,
      .part 12 12 18, .part 12 12 18, .part 12 12 18, .part 12 7 513, .part 12 7 513]⟩]

/-- The windows up to chunk 40 of the certificate for weight 6. -/
def known6_40 : List (List State) := known6_39 ++ [lines6_40.map Line.state]

/-- Chunk 40 of the certificate for weight 6 passes the check. -/
theorem check6_40 : chunkOK 6 parts known6_39 [] lines6_40 = true := by
  decide +kernel

/-- Lines 397 to 406 of the certificate for weight 6. -/
def lines6_41 : List Line := [
  ⟨5, 1852673427797059126777135760139006547953064953180872166171761983257841225441824,
    74000, 0, .between 1 2, [
      .part 12 6 258, .part 12 12 18, .part 12 7 513, .part 12 12 18, .part 12 12 18,
      .part 12 12 18, .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 7 513,
      .part 12 7 513, .part 12 7 513, .part 12 12 18, .part 12 12 18, .part 12 12 18,
      .part 12 12 18, .part 12 12 18, .part 12 12 18, .part 12 7 513, .part 12 7 513,
      .part 12 7 513]⟩,
  ⟨4, 8736,
    8736, 0, .between 1 2, [
      .part 12 7 513, .earlier 40 18 12816 false, .earlier 40 18 12576 false,
      .earlier 40 19 12816 false, .earlier 41 0 274960 false, .earlier 40 19 8976 false,
      .earlier 41 0 274720 false, .earlier 40 19 8976 false, .earlier 41 0 274720 false,
      .earlier 40 19 12816 false, .earlier 41 0 274960 false, .earlier 40 19 12816 false,
      .earlier 41 0 274960 false, .earlier 40 19 8976 false, .earlier 41 0 274720 false,
      .part 12 6 258, .part 12 6 258, .part 12 6 513, .part 12 7 513, .part 12 7 513,
      .part 12 6 513, .part 12 7 513, .part 12 7 513, .part 12 6 513, .part 12 6 513,
      .part 12 6 258, .part 12 7 513, .part 12 7 513, .part 12 6 258, .part 12 7 513,
      .part 12 7 513, .part 12 6 513, .part 12 6 513, .part 12 6 258, .part 12 6 258,
      .part 12 6 258, .part 12 6 513, .part 12 7 513, .part 12 7 513, .part 12 7 513,
      .part 12 6 258, .part 12 6 513, .part 12 7 513, .part 12 7 513, .part 12 7 513]⟩,
  ⟨4, 12554203470773361527671578846415332836927077371797714240032,
    8464, 0, .between 1 2, [
      .part 12 6 258, .part 12 12 18, .part 12 7 513, .part 12 12 18, .part 12 12 18,
      .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 12 18,
      .part 12 12 18, .part 12 12 18, .part 12 12 18, .part 12 7 513, .part 12 7 513]⟩,
  ⟨4, 112987831236960255142840784525901941840547156523744860570144,
    4368, 0, .between 1 2, [
      .part 12 6 258, .part 12 12 18, .part 12 7 513, .part 12 12 18, .part 12 12 18,
      .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 12 18,
      .part 12 12 18, .part 12 12 18, .part 12 12 18, .part 12 7 513, .part 12 7 513]⟩,
  ⟨5, 1852673427797059126789689963609779909480736532027287499003966694146769294459424,
    74000, 0, .between 1 2, [
      .part 12 6 258, .part 12 12 18, .part 12 7 513, .part 12 12 18, .part 12 12 18,
      .part 12 12 18, .part 12 7 513, .part 12 7 513, .part 12 7 513, .part 12 7 513,
      .part 12 7 513, .part 12 7 513, .part 12 12 18, .part 12 12 18, .part 12 12 18,
      .part 12 12 18, .part 12 12 18, .part 12 12 18, .part 12 7 513, .part 12 7 513,
      .part 12 7 513]⟩,
  ⟨4, 12554203470773361527671578846415332832204710888928069026336,
    8736, 0, .between 1 2, [
      .part 12 7 513, .earlier 41 2 12816 false, .earlier 41 2 12576 false,
      .earlier 41 3 12816 false, .earlier 41 4 274960 false, .earlier 41 3 12576 false,
      .earlier 41 4 274720 false, .earlier 41 3 12576 false, .earlier 41 4 274720 false,
      .earlier 41 3 12816 false, .earlier 41 4 274960 false, .earlier 41 3 12816 false,
      .earlier 41 4 274960 false, .earlier 41 3 12576 false, .earlier 41 4 274720 false,
      .part 12 6 258, .part 12 6 258, .part 12 6 513, .part 12 7 513, .part 12 7 513,
      .part 12 6 513, .part 12 7 513, .part 12 7 513, .part 12 6 513, .part 12 6 513,
      .part 12 6 258, .part 12 7 513, .part 12 7 513, .part 12 6 258, .part 12 7 513,
      .part 12 7 513, .part 12 6 513, .part 12 6 513, .part 12 6 258, .part 12 6 258,
      .part 12 6 258, .part 12 6 513, .part 12 7 513, .part 12 7 513, .part 12 7 513,
      .part 12 6 258, .part 12 6 513, .part 12 7 513, .part 12 7 513, .part 12 7 513]⟩,
  ⟨3, 544,
    544, 0, .neighbour, [
      .earlier 40 12 8496 false, .earlier 40 15 8496 true, .earlier 41 1 12816 false,
      .earlier 41 5 12816 false]⟩,
  ⟨3, 680564733841876926926749214863536422944,
    544, 0, .neighbour, [
      .earlier 40 13 8496 false, .earlier 40 13 4656 true, .earlier 41 5 8976 false,
      .earlier 41 5 4896 true]⟩,
  ⟨2, 32,
    32, 0, .neighbour, [
      .earlier 40 14 288 false, .earlier 40 16 288 true, .earlier 41 6 528 false,
      .earlier 41 7 528 false]⟩,
  ⟨1, 0,
    0, 0, .neighbour, [
      .earlier 40 17 16 false, .earlier 40 17 16 true, .earlier 41 8 16 false,
      .earlier 41 8 16 true]⟩]

/-- The windows up to chunk 41 of the certificate for weight 6. -/
def known6_41 : List (List State) := known6_40 ++ [lines6_41.map Line.state]

/-- Chunk 41 of the certificate for weight 6 passes the check. -/
theorem check6_41 : chunkOK 6 parts known6_40 [] lines6_41 = true := by
  decide +kernel

end Cluster.Quiv.Certificate
